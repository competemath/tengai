import Lean
open Lean

/-!
# tengai-init-sigs: compiler-independent structural signatures of Lean `Init`

`lake exe tengai-init-sigs` prints one tab-separated line `name<TAB>kind<TAB>univ_arity<TAB>struct_fnv1a`
for every constant in `Init`, including internal `_private.Init.*` and `*._proof_N` subproofs whose numbering
shifts across Lean minor releases even when public `Init` signatures stay identical. Used by `tools/toolchain_lens.py`.
-/

namespace TengaiInitSigs

def fnvMix (h : UInt64) (x : UInt64) : UInt64 :=
  (h ^^^ x) * 1099511628211

def fnvStr (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun acc b => fnvMix acc b.toUInt64) h

def nameCanon (n : Name) : String :=
  String.intercalate "." (n.components.map fun
    | .str _ s => s
    | .num _ k => toString k
    | .anonymous => "")

partial def canonLevel (h : UInt64) : Level → UInt64
  | .zero => fnvMix h 1
  | .succ l => canonLevel (fnvMix h 2) l
  | .max a b => canonLevel (canonLevel (fnvMix h 3) a) b
  | .imax a b => canonLevel (canonLevel (fnvMix h 4) a) b
  | .param n => fnvStr (fnvMix h 5) (nameCanon n)
  | .mvar _ => fnvMix h 6

partial def canonExpr (h : UInt64) : Expr → UInt64
  | .bvar i => fnvMix (fnvMix h 10) i.toUInt64
  | .sort u => canonLevel (fnvMix h 11) u
  | .const n us => us.foldl canonLevel (fnvStr (fnvMix h 12) (nameCanon n))
  | .app f a => canonExpr (canonExpr (fnvMix h 13) f) a
  | .lam _ d b _ => canonExpr (canonExpr (fnvMix h 14) d) b
  | .forallE _ d b _ => canonExpr (canonExpr (fnvMix h 15) d) b
  | .letE _ t v b _ => canonExpr (canonExpr (canonExpr (fnvMix h 16) t) v) b
  | .lit (.natVal k) => fnvStr (fnvMix h 17) (toString k)
  | .lit (.strVal s) => fnvStr (fnvMix h 18) s
  | .mdata _ e => canonExpr h e
  | .proj s i e => canonExpr (fnvMix (fnvStr (fnvMix h 19) (nameCanon s)) i.toUInt64) e
  | .fvar _ => fnvMix h 20
  | .mvar _ => fnvMix h 21

end TengaiInitSigs

open TengaiInitSigs in
unsafe def main (_args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} (loadExts := false)
  for (n, ci) in env.constants.toList do
    let kind := match ci with
      | .axiomInfo _ => "ax"
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | .opaqueInfo _ => "opq"
      | .quotInfo _ => "quot"
      | .inductInfo _ => "ind"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
    let pub := if n.isInternal || n.hasMacroScopes then "internal" else "public"
    let sig := canonExpr 14695981039346656037 ci.type
    let valSig := match ci with
      | .defnInfo d => toString (canonExpr 14695981039346656037 d.value)
      | _ => ""
    IO.println s!"{nameCanon n}\t{kind}\t{ci.levelParams.length}\t{sig}\t{pub}\t{valSig}"
  return 0
