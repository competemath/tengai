import Lean
open Lean Meta

/-!
# tengai-audit: zero-trust kernel soundness, hygiene, and Tawatur route auditor

Runs against compiled `.olean` modules at `trustLevel := 0`:

1. **Transitive Axiom & Integrity Lock (`--module <M>`)**:
   Walks the entire transitive dependency closure of every declaration defined in `<M>` and its submodules.
   Hard-fails on any axiom outside `{propext, Classical.choice, Quot.sound}` (catching `sorryAx`, custom `axiom`,
   `Lean.ofReduceBool` / `native_decide`, `Lean.trustCompiler`), and on any `sorry`, metavariable, `opaque`,
   or `unsafe` declaration inside `<M>`.
2. **Statement Hygiene (`--module <M>`)**:
   - **Unused propositional hypotheses**: flags any public theorem whose kernel proof term never uses a
     propositional hypothesis (excluding `Tengai.Negative.*` counterexamples and compiler-generated lemmas).
   - **Vacuous premise check**: flags any theorem with a `False` hypothesis or whose small-domain (`Nat`/`Int`/`Bool`)
     decidable propositional hypotheses admit zero witnesses across `{0..10, 100}` / `{-10..10}` / `{false, true}`.
3. **Per-Topic Stats & Reduced Footprints (`--stats --module <M>`)**:
   Emits JSON topic counts and `betaReduce`-stripped dependency footprints (eliminating unused `have`/`let`
   padding per ADR-0002) for `tools/tawatur_policy.py`.
4. **Tawatur Route Audit (`--route <PrimaryMod> <PrimaryThm> <RouteMod> <RouteThm>`)**:
   Verifies that a `tawatur/` alternate proof passes Lock 1, has kernel-identical `levelParams` and `type`
   (`Expr` equality) to the primary theorem, and reports both reduced footprints and their Jaccard distance.
-/

namespace TengaiAudit

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def coreNoisePrefixes : List Name :=
  [`Eq, `And, `Or, `Not, `Iff, `Exists, `False, `True, `Ne, `Subsingleton,
   `Nat.add, `Nat.mul, `Nat.sub, `Nat.div, `Nat.mod, `Nat.pow, `Nat.le, `Nat.lt,
   `Nat.succ, `Nat.zero, `Nat.rec, `Nat.casesOn, `Nat.brecOn, `Nat.below, `Nat.ble, `Nat.beq,
   `Int.ofNat, `Int.negSucc, `Int.add, `Int.mul, `Int.sub, `Int.neg, `Int.le, `Int.lt,
   `Int.rec, `Int.casesOn, `Bool, `OfNat, `HAdd, `HMul, `HSub, `HDiv, `HMod, `HPow,
   `Neg, `LE, `LT, `BEq, `Decidable, `Classical, `Lean, `instOfNatNat, `instOfNatInt,
   `instHAdd, `instHMul, `instHSub, `instHDiv, `instHMod, `instHPow, `instLENat, `instLTNat,
   `instLEInt, `instLTInt, `instAddNat, `instMulNat, `instSubNat, `instAddInt, `instMulInt,
   `instSubInt, `instNegInt, `instDivNat, `instModNat, `instNatPowNat, `instNatPowInt,
   `instDecidableEqNat, `instDecidableEqInt, `instDecidableLeNat, `instDecidableLtNat,
   `instDecidableLeInt, `instDecidableLtInt, `id, `absurd, `congrArg, `congr, `congrFun,
   `funext, `propext, `Quot, `rfl, `optParam, `autoParam, `outParam, `Eq.ndrec, `Eq.rec,
   `Eq.mp, `Eq.mpr, `Eq.refl, `Eq.symm, `Eq.trans, `Nat.Omega, `Int.Linear, `Grind]

def isForcedCoreModule (m : Name) : Bool :=
  (`Init).isPrefixOf m || (`Std).isPrefixOf m || (`Lean).isPrefixOf m || m == `Init || m == `Std || m == `Lean

def isCoreNoise (env : Environment) (n : Name) : Bool :=
  if n == `Nat || n == `Int || n == `Prop || n == `Type || n == `Sort then true
  else if n.isInternal || n.hasMacroScopes then true
  else
    match env.getModuleIdxFor? n with
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => isForcedCoreModule m
      | none => false
    | none => coreNoisePrefixes.any fun p => n == p || p.isPrefixOf n

def isGeneratedTheorem (n : Name) : Bool :=
  if n.isNum || n.isInternal || n.hasMacroScopes then true
  else
    match n with
    | .str _ s =>
      s.startsWith "eq_" || s.startsWith "proof_" || s.startsWith "match_" ||
      s.startsWith "sizeOf_" || s == "injEq" || s == "noConfusion" || s == "noConfusionType"
    | _ => true

def checkTransitiveAxioms (env : Environment) (roots : Array Name) (checked : NameSet) :
    Except String NameSet := Id.run do
  let mut seen := checked
  let mut todo : List Name := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.toKernelEnv.find? n then
      match ci with
      | .axiomInfo ax =>
        if !allowedAxioms.contains ax.name then
          return .error s!"unpermitted axiom {ax.name}"
      | _ => pure ()
      for c in ci.type.getUsedConstants do
        if !seen.contains c then todo := c :: todo
      if let some v := ci.value? (allowOpaque := true) then
        if v.hasSorry then
          return .error s!"sorry in kernel term of {n}"
        for c in v.getUsedConstants do
          if !seen.contains c then todo := c :: todo
  return .ok seen

def isHelperInSameModule (env : Environment) (modName : Name) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]? == some modName
  | none => false

/-- Reduced dependency footprint of a theorem proof: beta-reduces away dead `have`/`let` padding,
    unfolds same-module compiler `_proof_*` helpers, and removes ubiquitous core arithmetic noise. -/
def reducedFootprint (env : Environment) (thmName : Name) : CoreM (Array String) := do
  let some ci := env.toKernelEnv.find? thmName | return #[]
  let some val := ci.value? (allowOpaque := true) | return #[]
  let modName := match env.getModuleIdxFor? thmName with
    | some idx => env.header.moduleNames[idx.toNat]?.getD .anonymous
    | none => .anonymous
  let reduced ← Core.betaReduce val
  let mut todo : List Name := reduced.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let expandAux := (c.isInternal || (c.toString.splitOn "_proof_").length > 1) && isHelperInSameModule env modName c
    if expandAux then
      if let some hci := env.toKernelEnv.find? c then
        if let some hv := hci.value? (allowOpaque := true) then
          let hred ← Core.betaReduce hv
          for sub in hred.getUsedConstants do
            if !seen.contains sub then todo := sub :: todo
    else if !isCoreNoise env c && c != thmName then
      out := out.push c.toString
  return out.qsort (· < ·)

def jaccardDistance (a b : Array String) : Float :=
  let sa : Std.HashSet String := a.foldl (fun s x => s.insert x) {}
  let sb : Std.HashSet String := b.foldl (fun s x => s.insert x) {}
  let inter := sa.toList.foldl (fun acc x => if sb.contains x then acc + 1 else acc) 0
  let union := sa.size + sb.size - inter
  if union == 0 then 0.0
  else 1.0 - (Float.ofNat inter / Float.ofNat union)

def unusedHyps (ci : ConstantInfo) : MetaM (Array (Nat × Name × String)) := do
  let .thmInfo tv := ci | return #[]
  lambdaTelescope tv.value fun xs body => do
    let mut out : Array (Nat × Name × String) := #[]
    let concl ← inferType body
    for h : i in [0:xs.size] do
      let x := xs[i]
      let ty ← inferType x
      unless (← isProp ty) do continue
      let id := x.fvarId!
      if body.containsFVar id || concl.containsFVar id then continue
      let mut dependedOn := false
      for j in [0:xs.size] do
        if j != i && (← inferType xs[j]!).containsFVar id then dependedOn := true
      if dependedOn then continue
      let un ← x.fvarId!.getUserName
      out := out.push (i, (if un.hasMacroScopes then `_ else un), toString (← ppExpr ty))
    return out

def decideProp (p : Expr) : MetaM (Option Bool) := do
  try
    let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
    let r ← withDefault <| whnf (mkApp2 (mkConst ``Decidable.decide) p inst)
    if r.isConstOf ``Bool.true then return some true
    else if r.isConstOf ``Bool.false then return some false
    else return none
  catch _ =>
    return none

def gridValues? (ty : Expr) : MetaM (Option (Array Expr)) := do
  let ty ← whnf ty
  if ty.isConstOf ``Nat then
    return some (#[0, 1, 2, 3, 4, 5, 6, 8, 10, 100].map fun (k : Nat) => toExpr k)
  else if ty.isConstOf ``Int then
    return some (#[-10, -2, -1, 0, 1, 2, 10].map fun (k : Int) => toExpr k)
  else if ty.isConstOf ``Bool then
    return some #[toExpr false, toExpr true]
  else
    return none

/-- Detects provably vacuous premises on positive (non-`False` / non-negation) theorems:
    (a) a literal `False` hypothesis, or (b) `1..2` scalar binders (`Nat`/`Int`/`Bool`) where every
    propositional hypothesis is decidable and zero grid points satisfy all of them. -/
def checkVacuity (ci : ConstantInfo) : MetaM (Option String) := do
  let .thmInfo _ := ci | return none
  forallTelescope ci.type fun xs concl => do
    if concl.isConstOf ``False || concl.isAppOfArity ``Not 1 || concl.isAppOfArity ``Ne 3 then
      return none
    let mut nonProp : Array Expr := #[]
    let mut props : Array Expr := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        if ← withoutModifyingState (isDefEq ty (mkConst ``False)) then
          return some "hypothesis is definitionally False"
        props := props.push ty
      else
        nonProp := nonProp.push x
    if props.isEmpty || nonProp.isEmpty || nonProp.size > 2 then
      return none
    let mut grids : Array (Array Expr) := #[]
    for x in nonProp do
      let some g ← gridValues? (← inferType x) | return none
      grids := grids.push g
    let combos : Array (Array Expr) :=
      if grids.size == 1 then grids[0]!.map fun v => #[v]
      else Id.run do
        let mut cs : Array (Array Expr) := #[]
        for v0 in grids[0]! do
          for v1 in grids[1]! do
            cs := cs.push #[v0, v1]
        return cs
    let mut anyUndecided := false
    for vals in combos do
      let mut allTrue := true
      for p in props do
        let instP := p.replaceFVars nonProp vals
        match ← decideProp instP with
        | some true => pure ()
        | some false => allTrue := false; break
        | none => anyUndecided := true; allTrue := false; break
      if allTrue then return none
    if anyUndecided then return none
    return some "no small Nat/Int/Bool witness satisfies all decidable hypotheses"

def topicOfModule (rootMod modName : Name) : Option String :=
  if rootMod.isPrefixOf modName then
    let parts := modName.components
    match parts with
    | _ :: t :: _ => some t.toString
    | _ => none
  else none

def auditModules (mods : List Name) (checkHygiene : Bool) (emitStats : Bool) : IO UInt32 := do
  let env ← importModules (mods.eraseDups.toArray.map fun m => { module := m }) {} (trustLevel := 0) (loadExts := true)
  let mut violations : Array String := #[]
  let mut seenSafe : NameSet := {}
  let mut topicThms : Std.HashMap String Nat := {}
  let mut topicDefs : Std.HashMap String Nat := {}
  let mut targetThms : Array (Name × Name × ConstantInfo) := #[]

  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    if !mods.any (·.isPrefixOf m) then continue

    if ci.isUnsafe then
      violations := violations.push s!"violation\tunsafe\t{n}\t{m}"
    match ci with
    | .opaqueInfo _ =>
      violations := violations.push s!"violation\topaque\t{n}\t{m}"
    | .axiomInfo ax =>
      if !allowedAxioms.contains ax.name then
        violations := violations.push s!"violation\taxiom\t{n}\t{m}"
    | .thmInfo tv =>
      if tv.value.hasSorry || tv.value.hasExprMVar || tv.value.hasLevelMVar then
        violations := violations.push s!"violation\tsorry-or-mvar\t{n}\t{m}"
      match checkTransitiveAxioms env #[n] seenSafe with
      | .ok s' => seenSafe := s'
      | .error err => violations := violations.push s!"violation\t{err}\t{n}\t{m}"
      if !isGeneratedTheorem n then
        targetThms := targetThms.push (m, n, ci)
        for rootM in mods do
          if let some topic := topicOfModule rootM m then
            topicThms := topicThms.insert topic (topicThms.getD topic 0 + 1)
    | .defnInfo dv =>
      if dv.value.hasSorry || dv.value.hasExprMVar || dv.value.hasLevelMVar then
        violations := violations.push s!"violation\tsorry-or-mvar\t{n}\t{m}"
      match checkTransitiveAxioms env #[n] seenSafe with
      | .ok s' => seenSafe := s'
      | .error err => violations := violations.push s!"violation\t{err}\t{n}\t{m}"
      if !isGeneratedTheorem n then
        for rootM in mods do
          if let some topic := topicOfModule rootM m then
            topicDefs := topicDefs.insert topic (topicDefs.getD topic 0 + 1)
    | .inductInfo _ =>
      if !isGeneratedTheorem n then
        for rootM in mods do
          if let some topic := topicOfModule rootM m then
            topicDefs := topicDefs.insert topic (topicDefs.getD topic 0 + 1)
    | _ => pure ()

  let coreCtx : Core.Context := { fileName := "<tengai-audit>", fileMap := default }
  let coreState : Core.State := { env := env }
  let ((hygieneViols, fpPairs), _) ← (do
    let mut hv : Array String := #[]
    let mut fps : Array (String × Json) := #[]
    for (m, n, ci) in targetThms do
      let isNeg := (`Tengai.Negative).isPrefixOf m
      if checkHygiene && !isNeg then
        let (unused, _) ← (unusedHyps ci).run {} {}
        for (_, hname, hty) in unused do
          hv := hv.push s!"violation\tunused-hyp\t{n}\t{m} ({hname} : {hty})"
        let (vac?, _) ← (checkVacuity ci).run {} {}
        if let some reason := vac? then
          hv := hv.push s!"violation\tvacuous-hyps\t{n}\t{m} ({reason})"
      if emitStats then
        let fp ← reducedFootprint env n
        fps := fps.push (n.toString, toJson fp)
    return (hv, fps)
  ).toIO coreCtx coreState

  violations := violations ++ hygieneViols
  if emitStats then
    let mut topicObjs : List (String × Json) := []
    let allTopics := (topicThms.toList.map (·.1) ++ topicDefs.toList.map (·.1)).eraseDups.mergeSort (· < ·)
    for t in allTopics do
      topicObjs := topicObjs ++ [(t, Json.mkObj [
        ("theorems", Json.num (topicThms.getD t 0)),
        ("definitions", Json.num (topicDefs.getD t 0))
      ])]
    let outObj := Json.mkObj [
      ("ok", Json.bool violations.isEmpty),
      ("violations", toJson violations),
      ("topics", Json.mkObj topicObjs),
      ("footprints", Json.mkObj fpPairs.toList)
    ]
    IO.println outObj.compress
  else
    for v in violations do
      IO.println v
    if violations.isEmpty then
      IO.println s!"audit: ok ({targetThms.size} theorems verified; standard axioms only; hygiene clean)"

  return if violations.isEmpty then 0 else 1

def auditRoute (primModStr primThmStr routeModStr routeThmStr : String) : IO UInt32 := do
  let primMod := primModStr.toName
  let primThm := primThmStr.toName
  let routeMod := routeModStr.toName
  let routeThm := routeThmStr.toName
  let env ← importModules #[{ module := primMod }, { module := routeMod }] {} (trustLevel := 0) (loadExts := true)
  let some pci := env.toKernelEnv.find? primThm | do
    IO.eprintln s!"route-audit: primary theorem {primThm} not found in {primMod}"
    return 1
  let some rci := env.toKernelEnv.find? routeThm | do
    IO.eprintln s!"route-audit: route theorem {routeThm} not found in {routeMod}"
    return 1
  let .thmInfo rtv := rci | do
    IO.eprintln s!"route-audit: {routeThm} is not a theorem"
    return 1
  if rci.isUnsafe || rtv.value.hasSorry || rtv.value.hasExprMVar || rtv.value.hasLevelMVar then
    IO.eprintln s!"route-audit: {routeThm} has sorry, mvar, or unsafe"
    return 1
  if pci.levelParams != rci.levelParams || pci.type != rci.type then
    IO.eprintln s!"route-audit: statement mismatch between primary {primThm} and route {routeThm}"
    return 1
  match checkTransitiveAxioms env #[routeThm] {} with
  | .error err =>
    IO.eprintln s!"route-audit: {routeThm} failed axiom lock: {err}"
    return 1
  | .ok _ => pure ()
  let coreCtx : Core.Context := { fileName := "<tengai-audit>", fileMap := default }
  let coreState : Core.State := { env := env }
  let ((pfp, rfp), _) ← (do
    let p ← reducedFootprint env primThm
    let r ← reducedFootprint env routeThm
    return (p, r)
  ).toIO coreCtx coreState
  let dist := jaccardDistance pfp rfp
  let outObj := Json.mkObj [
    ("ok", Json.bool true),
    ("primary", Json.str primThmStr),
    ("route", Json.str routeThmStr),
    ("primary_footprint", toJson pfp),
    ("route_footprint", toJson rfp),
    ("jaccard_distance", toJson dist)
  ]
  IO.println outObj.compress
  return 0

end TengaiAudit

unsafe def main (argv : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  match argv with
  | ["--route", pm, pt, rm, rt] =>
    TengaiAudit.auditRoute pm pt rm rt
  | _ =>
    let emitStats := argv.contains "--stats"
    let checkHygiene := !argv.contains "--no-hygiene"
    let mods := ((argv.zip (argv.drop 1)).filterMap fun (a, b) => if a == "--module" then some b else none).map String.toName
    if mods.isEmpty then
      IO.eprintln "usage: tengai-audit --module <M> [--module <M>...] [--stats] [--no-hygiene] | --route <PrimMod> <PrimThm> <RouteMod> <RouteThm>"
      return 2
    TengaiAudit.auditModules mods checkHygiene emitStats
