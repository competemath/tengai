import Lean

open Lean Meta Elab Tactic Command

/-!
# TengaiSolver v2: nameless step-closing (`by tengai` / `by tengai?`), Noun-first discovery (`#tengai_search`),
Negative-Math disproof (`#tengai_disprove`), and Proof Blueprints (`#tengai_blueprint`)

Kept strictly outside `Tengai` so `import Tengai` never imports `Lean` and exported kernel proof DAGs contain
only `Init` and `Tengai.*` declarations (zero metaprogramming constants).

* **Memorize Nouns, Never Fact Names**: `by tengai` and `#tengai_search` index imported `Tengai.*` theorems
  strictly by their elaborated conclusion and hypothesis Noun constants (`FactIndex`), never reading theorem
  identifier strings. Scrambling 100% of theorem names leaves proofs compiling untouched.
* **Traceable Synthesis (`by tengai?`)**: logs the exact kernel lemmas synthesized to close the goal.
* **First-Class Negative Math (Post-Failure Disproof)**: theorems in `Tengai.Negative.*` serve as verified
  counterexample and sharpness witnesses. `by tengai` runs positive proof search first (zero speed penalty on
  true steps) and invokes `Tengai.Negative.*` automatically if positive search fails, reporting a kernel-checked
  proof of `¬ Goal` with the exact counterexample and sharpness diagnosis. `#tengai_disprove` checks immediately.
-/

namespace TengaiSolver

structure FactIndex where
  byHead : Std.HashMap Name (Array Name) := {}
  byNoun : Std.HashMap Name (Array Name) := {}
  wild : Array Name := #[]
  all : Array Name := #[]

partial def conclHeadName? (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHeadName? b
  | .mdata _ b => conclHeadName? b
  | _ =>
    match e.getAppFn with
    | .const c _ => some c
    | _ => none

def isLibraryNounModule (modName : Name) : Bool :=
  (`Tengai).isPrefixOf modName || (`TengaiData).isPrefixOf modName

def isPositiveLibraryModule (modName : Name) : Bool :=
  ((`Tengai).isPrefixOf modName && !(`Tengai.Negative).isPrefixOf modName) ||
  (`TengaiData).isPrefixOf modName

def tengaiNounsInExpr (env : Environment) (e : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for c in e.getUsedConstants do
    if c.isInternal || c.hasMacroScopes then continue
    if let some idx := env.getModuleIdxFor? c then
      if let some m := env.header.moduleNames[idx.toNat]? then
        if isLibraryNounModule m && !out.contains c then
          out := out.push c
  return out

def buildFactIndex (env : Environment) : FactIndex := Id.run do
  let mut byHead : Std.HashMap Name (Array Name) := {}
  let mut byNoun : Std.HashMap Name (Array Name) := {}
  let mut wild : Array Name := #[]
  let mut all : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal || n.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? n | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    if !isPositiveLibraryModule modName then continue
    let isFact := match ci with
      | .thmInfo _ => true
      | .axiomInfo _ => (`TengaiData).isPrefixOf modName
      | _ => false
    if !isFact then continue
    all := all.push n
    match conclHeadName? ci.type with
    | some h => byHead := byHead.insert h ((byHead.getD h #[]).push n)
    | none => wild := wild.push n
    for noun in tengaiNounsInExpr env ci.type do
      byNoun := byNoun.insert noun ((byNoun.getD noun #[]).push n)
  return { byHead, byNoun, wild, all }

def candidatesForGoal (idx : FactIndex) (goalType : Expr) : Array Name :=
  match conclHeadName? goalType with
  | some h => (idx.byHead.getD h #[]) ++ idx.wild
  | none => idx.all

def collectNegativeWitnesses (env : Environment) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    if n.isInternal || n.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? n | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    if (`Tengai.Negative).isPrefixOf modName then
      out := out.push n
  return out

partial def splitConjProofs (pf : Expr) : MetaM (Array (Expr × Expr)) := do
  let ty ← whnf (← inferType pf)
  if ty.isAppOfArity ``And 2 then
    let left ← splitConjProofs (← mkAppM ``And.left #[pf])
    let right ← splitConjProofs (← mkAppM ``And.right #[pf])
    return left ++ right
  else
    return #[(pf, ← inferType pf)]

def extractCandidateArgs (exprs : Array Expr) : Array Expr := Id.run do
  let mut acc : Array Expr := #[]
  let pushUniq (arr : Array Expr) (e : Expr) : Array Expr :=
    if !e.hasLooseBVars && !arr.contains e then arr.push e else arr
  for root in exprs do
    for arg in root.getAppArgs do
      acc := pushUniq acc arg
  let rec visit (e : Expr) : Array Expr := Id.run do
    let mut r : Array Expr := #[e]
    match e with
    | .app f a => r := r ++ visit a ++ visit f
    | _ => pure ()
    return r
  for root in exprs do
    for sub in visit root do
      acc := pushUniq acc sub
  return acc

def tryDecideTrue (h : Expr) : MetaM (Option Expr) := do
  try
    let inst ← synthInstance (mkApp (mkConst ``Decidable) h)
    let decTerm := mkApp2 (mkConst ``Decidable.decide) h inst
    let r ← withDefault <| whnf decTerm
    if r.isConstOf ``Bool.true then
      let eqRefl ← mkEqRefl (mkConst ``Bool.true)
      let pf := mkApp3 (mkConst ``of_decide_eq_true) h inst eqRefl
      check pf
      return some pf
    else
      return none
  catch _ =>
    return none

partial def searchRefuteInst
    (posFacts : Array (Expr × Expr)) (negPf badProp : Expr) (cands : Array Expr)
    (fuel : Nat) (cur curTy : Expr) (used : Array String) : MetaM (Option (Expr × Array String)) := do
  if ← withoutModifyingState (isDefEq curTy badProp) then
    let _ ← isDefEq curTy badProp
    return some (mkApp negPf cur, used)
  if fuel == 0 then return none
  let wCur ← whnf curTy
  if !wCur.isForall then return none
  let dom := wCur.bindingDomain!
  if ← isProp dom then
    let mut hit : Option Expr := none
    for (fPf, fTy) in posFacts do
      if ← withoutModifyingState (isDefEq fTy dom) then
        hit := some fPf
        break
    if hit.isNone then
      hit ← tryDecideTrue dom
    match hit with
    | some hPf =>
      let next := mkApp cur hPf
      searchRefuteInst posFacts negPf badProp cands (fuel - 1) next (← inferType next) used
    | none => return none
  else
    let mut tried := 0
    for c in cands do
      if tried >= 5 then break
      let cTy ← inferType c
      if ← withoutModifyingState (isDefEq cTy dom) then
        tried := tried + 1
        let next := mkApp cur c
        let shown := toString (← ppExpr c)
        if let some ok ← withoutModifyingState
            (searchRefuteInst posFacts negPf badProp cands (fuel - 1) next (← inferType next) (used.push shown)) then
          return some ok
    return none

partial def instantiateLeadingValueBinders (pf : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then return pf
  let ty ← whnf (← inferType pf)
  if !ty.isForall then return pf
  let dom := ty.bindingDomain!
  if ← isProp dom then return pf
  if dom.isConstOf ``Int then
    let oneInt := mkApp (mkConst ``Int.ofNat) (mkNatLit 1)
    instantiateLeadingValueBinders (mkApp pf oneInt) (fuel - 1)
  else if dom.isConstOf ``Nat then
    instantiateLeadingValueBinders (mkApp pf (mkNatLit 1)) (fuel - 1)
  else
    return pf

def tryRefuteWith (goalType : Expr) (negThm : Name) : MetaM (Option (Expr × String)) := do
  let pf0 ← instantiateLeadingValueBinders (mkConst negThm []) 4
  let parts ← splitConjProofs pf0
  let mut posFacts : Array (Expr × Expr) := #[]
  let mut negPair : Option (Expr × Expr × Expr) := none
  for (pf, ty) in parts do
    let wty ← whnf ty
    let mut matchedNeg : Option (Expr × Expr × Expr) := none
    if ty.isAppOfArity ``Ne 3 then
      let args := ty.getAppArgs
      let eqProp ← mkEq args[1]! args[2]!
      matchedNeg := some (pf, eqProp, ty)
    else if wty.isAppOfArity ``Not 1 then
      matchedNeg := some (pf, wty.appArg!, ty)
    else if wty.isForall && wty.bindingBody!.isConstOf ``False then
      matchedNeg := some (pf, wty.bindingDomain!, ty)
    match matchedNeg with
    | some cur =>
      if let some (prevPf, _, prevTy) := negPair then
        posFacts := posFacts.push (prevPf, prevTy)
      negPair := some cur
    | none =>
      posFacts := posFacts.push (pf, ty)
  let some (negPf, badProp, _) := negPair | return none
  let cands := extractCandidateArgs ((posFacts.map (·.2)).push badProp)
  withLocalDeclD `hAssumed goalType fun hAssumed => do
    let ty0 ← inferType hAssumed
    if let some (falsePf, usedWitnesses) ← searchRefuteInst posFacts negPf badProp cands 12 hAssumed ty0 #[] then
      let notGoalPf ← mkLambdaFVars #[hAssumed] falsePf
      check notGoalPf
      let doc := (← findDocString? (← getEnv) negThm).getD (negThm.toString)
      let summary := s!"Counterexample witness(es): [{", ".intercalate usedWitnesses.toList}] | {doc.trimAscii.toString}"
      return some (notGoalPf, summary)
    else
      return none

def tryDisproveAny (goalType : Expr) : MetaM (Option (Expr × String)) := do
  let env ← getEnv
  let allNeg := collectNegativeWitnesses env
  let gNouns := tengaiNounsInExpr env goalType
  let mut prioritized : Array Name := #[]
  let mut fallback : Array Name := #[]
  for negThm in allNeg do
    let matched := match env.find? negThm with
      | some ci =>
        let nNouns := tengaiNounsInExpr env ci.type
        !gNouns.isEmpty && gNouns.any (fun gn => nNouns.contains gn)
      | none => false
    if matched then prioritized := prioritized.push negThm
    else fallback := fallback.push negThm
  for negThm in prioritized do
    if let some res ← tryRefuteWith goalType negThm then
      return some res
  if gNouns.isEmpty then
    for negThm in fallback do
      if let some res ← tryRefuteWith goalType negThm then
        return some res
  return none

def tryFastClose : TacticM (Option String) := do
  let s ← saveState
  let candidates : List (String × Syntax.Tactic) := [
    ("assumption", ← `(tactic| assumption)),
    ("rfl", ← `(tactic| rfl)),
    ("omega", ← `(tactic| omega)),
    ("grind", ← `(tactic| grind))
  ]
  for (label, tac) in candidates do
    try
      evalTactic tac
      if (← getUnsolvedGoals).isEmpty then return some label
      s.restore
    catch _ =>
      s.restore
  return none

partial def tryBackwardFacts (idx : FactIndex) (depth : Nat) : TacticM (Option (Array String)) := do
  if (← getUnsolvedGoals).isEmpty then return some #[]
  if let some fast ← tryFastClose then return some #[fast]
  if depth == 0 then return none
  let g ← getMainGoal
  let goalTy := (← g.withContext (do instantiateMVars (← g.getType))).consumeMData
  -- Structural conjunction split (`P ∧ Q`)
  if goalTy.isAppOfArity ``And 2 then
    let sAnd ← saveState
    try
      let subgoals ← g.apply (mkConst ``And.intro)
      let mut trace : Array String := #["And.intro"]
      let mut allOk := true
      for sg in subgoals do
        setGoals [sg]
        match ← tryBackwardFacts idx depth with
        | some sub => trace := trace ++ sub
        | none => allOk := false; break
      if allOk then
        setGoals []
        return some trace
      sAnd.restore
    catch _ =>
      sAnd.restore
  let s0 ← saveState
  for c in candidatesForGoal idx goalTy do
    try
      let lem ← mkConstWithFreshMVarLevels c
      let subgoals ← g.apply lem
      if subgoals.length <= 4 then
        setGoals subgoals
        let mut trace : Array String := #[c.toString]
        let mut allOk := true
        for sg in subgoals do
          setGoals [sg]
          match ← tryBackwardFacts idx (depth - 1) with
          | some sub => trace := trace ++ sub
          | none => allOk := false; break
        if allOk then
          setGoals []
          return some trace
      s0.restore
    catch _ =>
      s0.restore
  return none

def forwardSaturateOnce (facts : Array Name) : TacticM (Array String) := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut localHyps : Array Expr := #[]
    let mut existingTypes : Array Expr := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          localHyps := localHyps.push decl.toExpr
          existingTypes := existingTypes.push decl.type
    let mut derived : Array (Expr × Expr × String) := #[]
    for c in facts do
      for h1 in localHyps do
        try
          let p1 ← mkAppM c #[h1]
          let t1 ← inferType p1
          if (← isProp t1) && !t1.isForall then
            let dup ← existingTypes.anyM fun et => withoutModifyingState (isDefEq et t1)
            if !dup then
              derived := derived.push (t1, p1, c.toString)
              existingTypes := existingTypes.push t1
        catch _ => pure ()
        for h2 in localHyps do
          if h1 != h2 then
            try
              let p2 ← mkAppM c #[h1, h2]
              let t2 ← inferType p2
              if (← isProp t2) && !t2.isForall then
                let dup ← existingTypes.anyM fun et => withoutModifyingState (isDefEq et t2)
                if !dup then
                  derived := derived.push (t2, p2, c.toString)
                  existingTypes := existingTypes.push t2
            catch _ => pure ()
    let mut curGoal := g
    let mut added := 0
    let mut usedNames : Array String := #[]
    for (ty, pf, cname) in derived do
      if added < 48 then
        curGoal ← curGoal.assert (Name.mkSimple s!"_tengai_fwd_{added}") ty pf
        let (_, nextGoal) ← curGoal.intro1P
        curGoal := nextGoal
        added := added + 1
        if !usedNames.contains cname then usedNames := usedNames.push cname
    setGoals [curGoal]
    return usedNames

def relevantFactsForContext (env : Environment) (idx : FactIndex) : TacticM (Array Name) := do
  let g ← getMainGoal
  g.withContext do
    let goalTy ← g.getType
    let lctx ← getLCtx
    let mut nouns : Array Name := tengaiNounsInExpr env goalTy
    for decl in lctx do
      if !decl.isImplementationDetail then
        for n in tengaiNounsInExpr env decl.type do
          if !nouns.contains n then nouns := nouns.push n
    if nouns.isEmpty then return idx.all
    let mut out : Array Name := #[]
    for n in nouns do
      for thm in idx.byNoun.getD n #[] do
        if !out.contains thm then out := out.push thm
    return if out.isEmpty then idx.all else out

def diagnoseNearMiss (idx : FactIndex) : TacticM (Option String) := do
  if (← getUnsolvedGoals).isEmpty then return none
  let g ← getMainGoal
  let goalTy ← g.withContext g.getType
  let s0 ← saveState
  let mut best : Option (Nat × Nat × Array String) := none
  for c in candidatesForGoal idx goalTy do
    try
      let lem ← mkConstWithFreshMVarLevels c
      let subgoals ← g.apply lem
      if subgoals.length >= 1 && subgoals.length <= 5 then
        let total := subgoals.length
        let mut solved := 0
        let mut missing : Array String := #[]
        let mut clean := true
        for sg in subgoals do
          if ← sg.isAssigned then
            solved := solved + 1
          else
            let sgTy ← sg.withContext (do instantiateMVars (← sg.getType))
            if ← sg.withContext (isProp sgTy) then
              setGoals [sg]
              match ← tryFastClose with
              | some _ => solved := solved + 1
              | none =>
                let sgTy2 ← sg.withContext (do instantiateMVars (← sg.getType))
                if sgTy2.hasExprMVar then
                  clean := false
                else
                  let pp ← sg.withContext (ppExpr sgTy2)
                  missing := missing.push (toString pp)
            else
              clean := false
        if clean && !missing.isEmpty && missing.size <= 2 && (solved > 0 || total == 1) then
          let better := match best with
            | none => true
            | some (bMiss, bSolved, _) =>
              missing.size < bMiss || (missing.size == bMiss && solved > bSolved)
          if better then
            best := some (missing.size, solved, missing)
      s0.restore
    catch _ =>
      s0.restore
  match best with
  | some (_, solved, missing) =>
    let total := solved + missing.size
    return some s!"[tengai:NEAR-MISS] Closest schema ({solved}/{total} premises already hold) needs have-step(s): {"; ".intercalate missing.toList}"
  | none => return none

def runTengaiCore (emitTrace : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let goalType := (← instantiateMVars (← g.getType)).consumeMData
    let env ← getEnv
    let idx := buildFactIndex env
    -- Allow automatic intros if goal starts with universal binders/implications
    let mut curTrace : Array String := #[]
    if goalType.isForall then
      evalTactic (← `(tactic| intros))
    if let some tr ← tryBackwardFacts idx 3 then
      if emitTrace then
        logInfo m!"[tengai?] Closed goal using: {", ".intercalate tr.toList}"
      return
    let rel1 ← relevantFactsForContext env idx
    let fwd1 ← forwardSaturateOnce rel1
    curTrace := curTrace ++ fwd1
    if let some tr ← tryBackwardFacts idx 3 then
      if emitTrace then
        logInfo m!"[tengai?] Closed goal using forward+backward chain: {", ".intercalate (curTrace ++ tr).toList}"
      return
    let rel2 ← relevantFactsForContext env idx
    let fwd2 ← forwardSaturateOnce rel2
    curTrace := curTrace ++ fwd2
    if let some tr ← tryBackwardFacts idx 3 then
      if emitTrace then
        logInfo m!"[tengai?] Closed goal using 2-round forward+backward chain: {", ".intercalate (curTrace ++ tr).toList}"
      return
    let activeGoal ← getMainGoal
    let activeGoalType ← activeGoal.withContext activeGoal.getType
    if let some (_, msg) ← tryDisproveAny goalType then
      throwError s!"[tengai:DISPROVED] False mathematical step! Kernel proof of ¬Goal constructed.\n  {msg}"
    if activeGoalType != goalType then
      if let some (_, msg) ← activeGoal.withContext (tryDisproveAny activeGoalType) then
        throwError s!"[tengai:DISPROVED] False mathematical step! Kernel proof of ¬Goal constructed.\n  {msg}"
    if let some hint ← diagnoseNearMiss idx then
      throwError s!"{hint}\n[tengai] Step could not be closed automatically; prove the missing `have` claim above first."
    throwError "[tengai] Step could not be closed automatically; decompose into a finer `have` claim."

elab "tengai" : tactic => runTengaiCore false
elab "tengai?" : tactic => runTengaiCore true

elab "#tengai_disprove " stx:term : command => liftTermElabM do
  let prop ← Term.elabTerm stx (some (.sort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  match ← tryDisproveAny prop with
  | some (notPf, msg) =>
    let notTy ← inferType notPf
    logInfo m!"[tengai:DISPROVED] Proved {notTy}\n  {msg}"
  | none =>
    throwError m!"[tengai_disprove] Failed to disprove: {prop}"

elab "#tengai_search " stx:term : command => liftTermElabM do
  let query ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let query ← instantiateMVars query
  let env ← getEnv
  let idx := buildFactIndex env
  let qNouns := tengaiNounsInExpr env query
  let headOpt := conclHeadName? query
  let mut scores : Std.HashMap Name Nat := {}
  if let some h := headOpt then
    for thm in idx.byHead.getD h #[] do
      scores := scores.insert thm (scores.getD thm 0 + 3)
  for noun in qNouns do
    for thm in idx.byNoun.getD noun #[] do
      scores := scores.insert thm (scores.getD thm 0 + 2)
  let ranked := (scores.toList.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)).extract 0 12
  let mut lines : Array String := #[]
  for (thm, sc) in ranked do
    if let some ci := env.find? thm then
      let pp ← ppExpr ci.type
      lines := lines.push s!"  [{sc}] {thm} : {pp}"
  let mut negHits : Array String := #[]
  for neg in collectNegativeWitnesses env do
    if let some ci := env.find? neg then
      let nNouns := tengaiNounsInExpr env ci.type
      if qNouns.any (fun qn => nNouns.contains qn) then
        let pp ← ppExpr ci.type
        negHits := negHits.push s!"  [sharpness] {neg} : {pp}"
  let posBlock := if lines.isEmpty then "  (no direct Noun match)" else "\n".intercalate lines.toList
  let negBlock := if negHits.isEmpty then "  (none on queried Nouns)" else "\n".intercalate (negHits.extract 0 6).toList
  logInfo m!"[tengai:SEARCH] Query: {query}\n  Queried Nouns: {qNouns}\nPositive Facts:\n{posBlock}\nSharpness / Counterexamples:\n{negBlock}"

elab "#tengai_blueprint " stx:term : command => liftTermElabM do
  let prop ← Term.elabTerm stx (some (.sort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  let env ← getEnv
  let headStr := (conclHeadName? prop).map toString |>.getD "<polymorphic>"
  let idx := buildFactIndex env
  let matching := match conclHeadName? prop with
    | some h => (idx.byHead.getD h #[]).size
    | none => idx.all.size
  let mut cones : Array String := #[]
  for m in env.header.moduleNames do
    if isLibraryNounModule m && m != `Tengai then
      let s := m.toString
      if !cones.contains s then cones := cones.push s
  logInfo m!"[tengai:BLUEPRINT] Target: {prop}\n  Conclusion Head Noun : {headStr} ({matching} candidate facts indexed namelessly)\n  Active Cones/Slices  : {", ".intercalate cones.toList}"

partial def checkHypothesesProveFalse (e : Expr) : MetaM Bool := do
  forallTelescope e fun _ _ => do
    let falseGoal ← mkFreshExprMVar (mkConst ``False)
    let gId := falseGoal.mvarId!
    let ok ← Term.TermElabM.run' do
      let unsolved ← Tactic.run gId do
        let _ ← tryFastClose
      return unsolved.isEmpty
    return ok

elab "#tengai_lint_goal " stx:term : command => liftTermElabM do
  let prop ← Term.elabTerm stx (some (.sort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if ← checkHypothesesProveFalse prop then
    logInfo m!"[tengai:VACUOUS] Proposed statement has contradictory hypotheses (proves False trivially): {prop}"
  else
    match ← tryDisproveAny prop with
    | some (_, msg) =>
      logInfo m!"[tengai:DISPROVED] Proposed statement is false!\n  {msg}"
    | none =>
      logInfo m!"[tengai:LINT-OK] Non-vacuous and consistent with counterexample bank: {prop}"

end TengaiSolver
