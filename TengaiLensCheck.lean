import Lean
open Lean

/-!
# tengai-lens-check: executable lens bridges verified by the Lean kernel (ADR-0003, invariant I1)

`lake exe tengai-lens-check BRIDGES.ndjson --module M1 [--module M2 ...]` reads one JSON bridge record a line
and checks every bridge directly through `Environment.addDeclCore` (the trusted kernel) against the unmodified
imported environment, refusing `sorryAx`, injected axioms, or type mismatches:

* `{"kind": "defeq", "old": ["Ns", "t_old"], "new": ["Ns", "t_new"]}`
  Kernel checks `fun h : t_old => (h : t_new)` and `fun h : t_new => (h : t_old)`.
* `{"kind": "strengthen", "old": ["Ns", "t_old"], "new": ["Ns", "t_new"], "fwd": "<term : New -> Old>"}`
  Elaborates `fwd` in a throwaway sandbox and checks `fwd : t_new -> t_old` in the unmodified kernel environment.
* `{"kind": "equiv", "old": [...], "new": [...], "fwd": "<New -> Old>", "bwd": "<Old -> New>"}`
  Kernel checks both `fwd : t_new -> t_old` and `bwd : t_old -> t_new`.
* `{"kind": "split", "old": [...], "new": [...], "residual": ["Ns", "R_prop"], "fwd": "<New -> R -> Old>", "bwd": "<Old -> New ∧ R>"}`
  Kernel checks `D_old ≃ D_new × R` with explicit residual proposition constant `residual`.
-/

namespace TengaiLensCheck

def fail {α : Type} (msg : String) : IO α := throw (IO.userError s!"lens-check: {msg}")

def nameOfJson (j : Json) : IO Name := do
  match j.getArr? with
  | .error e => fail s!"expected name array: {e}"
  | .ok arr =>
    let mut n := Name.anonymous
    for c in arr do
      match c with
      | Json.str s => n := Name.str n s
      | Json.num k => n := Name.num n k.mantissa.toNat
      | _ => fail "a name component must be a string or number"
    pure n

def strField (j : Json) (k : String) : IO String :=
  match j.getObjValAs? String k with
  | .ok s => pure s
  | .error e => fail s!"{k}: {e}"

def objField (j : Json) (k : String) : IO Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error e => fail s!"{k}: {e}"

def kernelCheckThm (env : Environment) (checkName : Name) (lps : List Name) (ty val : Expr) : IO Unit := do
  if val.hasSorry || val.hasExprMVar || val.hasLevelMVar then
    fail s!"{checkName}: bridge term contains sorry or unresolved metavariables"
  let decl := Declaration.thmDecl {
    toConstantVal := { name := checkName, levelParams := lps, type := ty }
    value := val
    all := [checkName]
  }
  match env.addDeclCore 0 512 decl none with
  | .ok env' =>
    -- Verify no sorryAx entered transitively
    let (_, st) := (CollectAxioms.collect checkName).run env' {}
    if st.axioms.contains ``sorryAx then
      fail s!"{checkName}: bridge depends on sorryAx"
  | .error ex =>
    fail s!"{checkName}: kernel refused bridge: {← (ex.toMessageData {}).toString}"

unsafe def elabSandboxProof (origEnv : Environment) (mods : Array Name) (idx : Nat) (tag : String)
    (lps : List Name) (expectedTy : Expr) (termSrc : String) : IO Unit := do
  let tmpDefName := Name.mkSimple s!"_tengai_lens_elab_{idx}_{tag}"
  let impLines := String.join (mods.toList.map fun m => s!"import {m}\n")
  let univDecl := if lps.isEmpty then "" else ".{" ++ ", ".intercalate (lps.map toString) ++ "}"
  -- Inject expected type into a sandbox env as an opaque target alias so the user term cannot alter the target type!
  let targetAlias := Name.mkSimple s!"_TengaiBridgeTarget_{idx}_{tag}"
  let aliasDecl := Declaration.defnDecl {
    toConstantVal := { name := targetAlias, levelParams := lps, type := .sort .zero }
    value := expectedTy
    hints := .abbrev
    safety := .safe
    all := [targetAlias]
  }
  let sandboxBase ← match origEnv.addDeclCore 0 512 aliasDecl none with
    | .ok e => pure e
    | .error ex => fail s!"target type is not a Prop: {← (ex.toMessageData {}).toString}"
  let targetRef := if lps.isEmpty then targetAlias.toString else s!"{targetAlias}.{" ++ ", ".intercalate (lps.map toString) ++ "}"
  let univCmd := if lps.isEmpty then "" else "universe " ++ " ".intercalate (lps.map toString) ++ "\n"
  let code := s!"{univCmd}theorem {tmpDefName}{univDecl} : {targetRef} := ({termSrc}\n)\n"
  let _ := impLines
  let ictx := Parser.mkInputContext code "<bridge>"
  let st ← Elab.IO.processCommands ictx { input := code, startPos := 0 } (Elab.Command.mkState sandboxBase {} {})
  for m in st.commandState.messages.toList do
    if m.severity == .error then
      fail s!"{tag} elaboration error: {← m.data.toString}"
  let some (.thmInfo tv) := st.commandState.env.find? tmpDefName
    | fail s!"{tag}: sandbox theorem was not produced"
  -- Now verify `tv.value` against the UNMODIFIED `origEnv` with exact `expectedTy` (I1: sandbox cannot smuggle axioms!)
  kernelCheckThm origEnv (Name.mkSimple s!"_tengai_kernel_verified_{idx}_{tag}") lps expectedTy tv.value

def constPropWithLevels (env : Environment) (n : Name) (expectedLps : List Name) : IO Expr := do
  let some ci := env.toKernelEnv.find? n | fail s!"unknown constant {n}"
  if ci.levelParams.length != expectedLps.length then
    fail s!"universe arity mismatch on {n}: {ci.levelParams.length} vs {expectedLps.length}"
  let subst := ci.levelParams.zip (expectedLps.map mkLevelParam)
  return ci.type.instantiateLevelParams (subst.map (·.1)) (subst.map (·.2))

unsafe def checkRow (env : Environment) (mods : Array Name) (idx : Nat) (j : Json) : IO String := do
  let kind ← strField j "kind"
  let oldName ← nameOfJson (← objField j "old")
  let newName ← nameOfJson (← objField j "new")
  let some oldCi := env.toKernelEnv.find? oldName | fail s!"unknown old constant {oldName}"
  let lps := oldCi.levelParams
  let oldTy := oldCi.type
  let newTy ← constPropWithLevels env newName lps
  match kind with
  | "defeq" =>
    let fwdTy := mkForall `_ .default newTy oldTy
    let fwdVal := mkLambda `_ .default newTy (.bvar 0)
    let bwdTy := mkForall `_ .default oldTy newTy
    let bwdVal := mkLambda `_ .default oldTy (.bvar 0)
    kernelCheckThm env (Name.mkSimple s!"_defeq_fwd_{idx}") lps fwdTy fwdVal
    kernelCheckThm env (Name.mkSimple s!"_defeq_bwd_{idx}") lps bwdTy bwdVal
    pure "defeq"
  | "strengthen" =>
    let fwdSrc ← strField j "fwd"
    let fwdTy := mkForall `_ .default newTy oldTy
    elabSandboxProof env mods idx "fwd" lps fwdTy fwdSrc
    pure "strengthen"
  | "equiv" =>
    let fwdSrc ← strField j "fwd"
    let bwdSrc ← strField j "bwd"
    elabSandboxProof env mods idx "fwd" lps (mkForall `_ .default newTy oldTy) fwdSrc
    elabSandboxProof env mods idx "bwd" lps (mkForall `_ .default oldTy newTy) bwdSrc
    pure "equiv"
  | "split" =>
    let resName ← nameOfJson (← objField j "residual")
    let resTy ← constPropWithLevels env resName lps
    let fwdSrc ← strField j "fwd"
    let bwdSrc ← strField j "bwd"
    let andNewRes := mkApp2 (mkConst ``And) newTy resTy
    let fwdTy := mkForall `_ .default newTy (mkForall `_ .default resTy oldTy)
    let bwdTy := mkForall `_ .default oldTy andNewRes
    elabSandboxProof env mods idx "split_fwd" lps fwdTy fwdSrc
    elabSandboxProof env mods idx "split_bwd" lps bwdTy bwdSrc
    pure "split"
  | other => fail s!"unknown bridge kind {other}"

end TengaiLensCheck

open TengaiLensCheck in
unsafe def main (argv : List String) : IO UInt32 := do
  enableInitializersExecution
  let mods := ((argv.zip (argv.drop 1)).filterMap fun (a, b) => if a == "--module" then some b.toName else none).toArray
  let posArgs := argv.filter fun a => !a.startsWith "--" && !(mods.contains a.toName)
  let some bridgesFile := posArgs.head? | do
    IO.eprintln "usage: tengai-lens-check BRIDGES.ndjson --module <M> [--module <M> ...]"
    return 2
  if mods.isEmpty then
    IO.eprintln "tengai-lens-check: at least one --module is required"
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 0) (loadExts := true)
  let mut counts : Std.HashMap String Nat := {}
  let mut total := 0
  for ln in (← IO.FS.lines bridgesFile) do
    let s := ln.trimAscii.toString
    if s.isEmpty then continue
    let j ← match Json.parse s with
      | .ok v => pure v
      | .error e => fail s!"invalid JSON on line {total + 1}: {e}"
    let k ← checkRow env mods total j
    counts := counts.insert k (counts.getD k 0 + 1)
    total := total + 1
  let pairs := counts.toList.map fun (k, n) => (k, toJson n)
  IO.println (Json.mkObj [("checked", toJson total), ("by_kind", Json.mkObj pairs)]).compress
  return 0
