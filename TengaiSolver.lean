import Lean

open Lean Meta Elab Tactic Command

/-!
# TengaiSolver: nameless step-closing (`by tengai`), Negative-Math disproof (`#tengai_disprove`), and Proof Blueprints (`#tengai_blueprint`)

Kept strictly outside `Tengai` so `import Tengai` never imports `Lean` and exported kernel proof DAGs contain
only `Init` and `Tengai.*` declarations (zero metaprogramming constants).

* **Memorize Nouns, Never Fact Names**: `by tengai` indexes imported `Tengai.*` theorems strictly by their
  elaborated conclusion head symbol (`FactIndex`), never reading theorem identifier strings. Scrambling 100%
  of theorem names leaves proofs compiling untouched.
* **First-Class Negative Math (Post-Failure Disproof)**: theorems in `Tengai.Negative.*` serve as verified
  counterexample and sharpness witnesses. `by tengai` runs positive proof search first (zero speed penalty on
  true steps) and invokes `Tengai.Negative.*` automatically if positive search fails, reporting a kernel-checked
  proof of `¬ Goal` with the exact counterexample and sharpness diagnosis. `#tengai_disprove` checks immediately.
-/

namespace TengaiSolver

structure FactIndex where
  byHead : Std.HashMap Name (Array Name) := {}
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

def buildFactIndex (env : Environment) : FactIndex := Id.run do
  let mut byHead : Std.HashMap Name (Array Name) := {}
  let mut wild : Array Name := #[]
  let mut all : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    if n.isInternal || n.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? n | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    if (`Tengai).isPrefixOf modName && !(`Tengai.Negative).isPrefixOf modName then
      all := all.push n
      match conclHeadName? ci.type with
      | some h => byHead := byHead.insert h ((byHead.getD h #[]).push n)
      | none => wild := wild.push n
  return { byHead, wild, all }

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
      if tried >= 8 then break
      let cTy ← inferType c
      if ← withoutModifyingState (isDefEq cTy dom) then
        tried := tried + 1
        let next := mkApp cur c
        let shown := toString (← ppExpr c)
        if let some ok ← withoutModifyingState
            (searchRefuteInst posFacts negPf badProp cands (fuel - 1) next (← inferType next) (used.push shown)) then
          return some ok
    return none

def tryRefuteWith (goalType : Expr) (negThm : Name) : MetaM (Option (Expr × String)) := do
  let pf0 := mkConst negThm []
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
    if let some (falsePf, usedWitnesses) ← searchRefuteInst posFacts negPf badProp cands 10 hAssumed ty0 #[] then
      let notGoalPf ← mkLambdaFVars #[hAssumed] falsePf
      check notGoalPf
      let doc := (← findDocString? (← getEnv) negThm).getD (negThm.toString)
      let summary := s!"Counterexample witness(es): [{", ".intercalate usedWitnesses.toList}] | {doc.trimAscii.toString}"
      return some (notGoalPf, summary)
    else
      return none

def tryDisproveAny (goalType : Expr) : MetaM (Option (Expr × String)) := do
  let env ← getEnv
  for negThm in collectNegativeWitnesses env do
    if let some res ← tryRefuteWith goalType negThm then
      return some res
  return none

def tryFastClose : TacticM Bool := do
  let s ← saveState
  for tac in [← `(tactic| assumption), ← `(tactic| rfl), ← `(tactic| omega), ← `(tactic| grind)] do
    try
      evalTactic tac
      if (← getUnsolvedGoals).isEmpty then return true
      s.restore
    catch _ =>
      s.restore
  return false

partial def tryBackwardFacts (idx : FactIndex) (depth : Nat) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if ← tryFastClose then return true
  if depth == 0 then return false
  let g ← getMainGoal
  let goalTy ← g.withContext g.getType
  let s0 ← saveState
  for c in candidatesForGoal idx goalTy do
    try
      let lem ← mkConstWithFreshMVarLevels c
      let subgoals ← g.apply lem
      if subgoals.length <= 3 then
        setGoals subgoals
        let mut allOk := true
        for sg in subgoals do
          setGoals [sg]
          if !(← tryBackwardFacts idx (depth - 1)) then
            allOk := false
            break
        if allOk then
          setGoals []
          return true
      s0.restore
    catch _ =>
      s0.restore
  return false

def forwardSaturateOnce (facts : Array Name) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut localHyps : Array Expr := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          localHyps := localHyps.push decl.toExpr
    let mut derived : Array (Expr × Expr) := #[]
    for c in facts do
      for h1 in localHyps do
        try
          let p1 ← mkAppM c #[h1]
          let t1 ← inferType p1
          if (← isProp t1) && !t1.isForall then
            derived := derived.push (t1, p1)
        catch _ => pure ()
        for h2 in localHyps do
          if h1 != h2 then
            try
              let p2 ← mkAppM c #[h1, h2]
              let t2 ← inferType p2
              if (← isProp t2) && !t2.isForall then
                derived := derived.push (t2, p2)
            catch _ => pure ()
    let mut curGoal := g
    let mut added := 0
    for (ty, pf) in derived do
      if added < 32 then
        curGoal ← curGoal.assert (Name.mkSimple s!"_tengai_fwd_{added}") ty pf
        let (_, nextGoal) ← curGoal.intro1P
        curGoal := nextGoal
        added := added + 1
    setGoals [curGoal]

elab "tengai" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goalType ← g.getType
    let idx := buildFactIndex (← getEnv)
    if ← tryBackwardFacts idx 2 then return
    forwardSaturateOnce idx.all
    if ← tryBackwardFacts idx 2 then return
    if let some (_, msg) ← tryDisproveAny goalType then
      throwError s!"[tengai:DISPROVED] False mathematical step! Kernel proof of ¬Goal constructed.\n  {msg}"
    throwError "[tengai] Step could not be closed automatically; decompose into a finer `have` claim."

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
    if (`Tengai).isPrefixOf m && m != `Tengai then
      let s := m.toString
      if !cones.contains s then cones := cones.push s
  logInfo m!"[tengai:BLUEPRINT] Target: {prop}\n  Conclusion Head Noun : {headStr} ({matching} candidate facts indexed namelessly)\n  Active Cones         : {", ".intercalate cones.toList}"

end TengaiSolver
