# Tengai

A canonical, zero-dependency (`Init`-only), multi-proof, multi-toolchain Lean 4 proving library and runtime for AI theorem provers, paired with on-demand general-mathematics `.olean` slices distilled from [Tengoku](https://github.com/competemath/tengoku) through [Tenro](https://github.com/competemath/tenro).

- **One canonical form (`conventions.toml`).** Every statement has one normalised syntactic and kernel shape (`tengai-normalise` produces it idempotently; `tengai-canon` enforces it on source and elaborated types).
- **Switchable, orthogonal Modes (`Tengai.Modes.*`).** Load only the domain cone a problem needs — `SurgicalRobotics`, `Physics`, `ControlOptimization`, `DiscreteAlgebra`, `Core`, or `Full` — so sibling specialisms never enter RAM or pollute proof search.
- **Seamless `Tengoku` general-math slices (`TengaiData.*`).** Mount deliberate LCA-layered `.olean` slices (`TengaiData.Foundation` + `TengaiData.Topic.<Slice>`) alongside any Mode for broad pure-math coverage with `+0.6 ms` import overhead and zero constant collisions.
- **Memorise Nouns, never theorem names (`TengaiSolver`).** `by tengai` and `by tengai?` index active Mode cones and mounted `TengaiData.*` slices by irreducible domain Noun constants rather than theorem identifier strings (`0%` degradation under `100%` theorem-name scrambling).
- **First-class Negative Math & Near-Miss Autopsy.** False subgoals are refuted with kernel-checked `¬ Goal` witnesses (`[tengai:DISPROVED]` / `#tengai_disprove`); almost-closed steps report the exact missing `have` premise (`[tengai:NEAR-MISS]`); proposed lemmas are checked for vacuity (`#tengai_lint_goal`).
- **Two-speed Tawatur multi-proof verification.** Mature cones (`≥ 90` public theorems) anchor their headline pillars with up to `3` genuinely independent proofs (`primary` in `Tengai/` + at most `route-1.lean` and `route-2.lean` in `tawatur/<id>/`, pairwise reduced-footprint Jaccard divergence `≥ 0.57`).
- **Stepped cross-toolchain lenses & independent kernel verification.** Developed on a single `HEAD` (`leanprover/lean4:v4.37.1`), continuously projected and kernel-replayed onto the prior two Lean 4 minor releases (`v4.36.0` and `v4.35.0`), and independently verified by OCaml [WARRANT](https://github.com/competemath/warrant).

Content flows one way, `tengoku -> tenro -> tengai`: `Tengai` never imports `Tengoku`, and per-theorem upstream lineage lives in `Tenro`'s append-only provenance ledger rather than `data/*.json`.

**Status: experimental (`0.x`; no `v1` before the owner's explicit approval, [docs/release-barrier.md](docs/release-barrier.md)).** Start with [docs/design.md](docs/design.md) and [docs/adr/](docs/adr/).

---

## 1. Switchable Modes (`Tengai.Modes.*`)

Import a dedicated Mode instead of the omnibus `Tengai` umbrella so unrelated specialisms never load:

| Mode CLI Key | Lean Import | Active Cones & Domain Coverage | Never Loads |
| :--- | :--- | :--- | :--- |
| `surgical-robotics` | `import Tengai.Modes.SurgicalRobotics` | `Geometry` (`Vec3`, `so(3)`, `ScaledSO3` group, `SE(3)` `ValidPose3`), `Robotics` (trocar RCM, arterial separating-plane keep-out, antagonistic tendon wrists, dual-trocar skew-shaft collision, anisotropic tissue palpation, discrete CBFs, passivity) + Robotics/Geometry counterexamples | `Tengai.Physics.*`, `Primes`, `Graphs` |
| `physics` | `import Tengai.Modes.Physics` | `Geometry` + `Physics` (central-force & 3D Steiner mechanics, Symplectic Leapfrog shadow Hamiltonians, 4D Minkowski Lorentz group & causality, Maxwell Poynting flux bounds, 2-level Bloch qubit unitary purity & dephasing, Robertson-Schrödinger uncertainty, Second-Law detailed balance) + Physics counterexamples | `Tengai.Robotics.*`, `Primes`, `Graphs` |
| `control-optimization` | `import Tengai.Modes.ControlOptimization` | `Bounds` (Bregman 3-point identity, firm non-expansiveness, L1 soft-thresholding, Huber Moreau envelope, Joseph-form discrete Kalman filter, receding-horizon MPC terminal Lyapunov certificates, Fenchel/saddle-point duality) + `ControlBarrier` & `KinematicsPassivity` | `Tengai.Physics.*`, `SurgicalRCM`, `DexterousTooling` |
| `discrete-algebra` | `import Tengai.Modes.DiscreteAlgebra` | `Arithmetic` (divisibility, Bezout, primes, modular arithmetic), `Combinatorics` (sums, Fibonacci, binomials, graphs), `Algebra` (Gaussian integers, Pell conic group, Hamilton quaternions, `SL(2, ℤ)`) + pure-math counterexamples | `Geometry`, `Robotics`, `Physics`, `KalmanMPC` |
| `core` | `import Tengai.Modes.Core` | `DiscreteAlgebra` + `Bounds.Inequalities` + `Bounds.HigherNorms` | `Geometry`, `Robotics`, `Physics` |
| `full` | `import Tengai` | All `7` mature cones (`1,005` public theorems) + all `Negative` counterexample banks + `55` Tawatur pillars | — |

### Mode Switcher, Auto-Router & Slice Coexistence CLI

```bash
# List all Modes and any mounted Tengoku slices
python3 tools/tengai_mode.py list --slices-dir /path/to/unpacked_slices

# Auto-route a goal or problem statement (< 2 ms, deterministic, zero LLM)
python3 tools/tengai_mode.py route "TrocarSafeClearance (applyPose3 T base) (applyPose3 T tip) trocar r"

# Emit a conflict-free Lean header combining a Mode + deliberate Tengoku slices + TengaiSolver
python3 tools/tengai_mode.py header --mode surgical-robotics --slice algebra-rings-linear --slices-dir /path/to/unpacked_slices

# Kernel-verify Mode isolation and multi-slice coexistence
python3 tools/tengai_mode.py verify-coexistence --slices-dir /path/to/unpacked_slices
```

---

## 2. Mounting Deliberate `Tengoku` Slices

General-mathematics slices promoted in [Tenro](https://github.com/competemath/tenro) (`tools/promote/deliberate_slices.py` + `tools/release/pack.py`) unpack into a `TengaiData/` directory (`TengaiData.Foundation` for shared closures plus `TengaiData.Topic.<Slice>` per topic). Putting that directory on `LEAN_PATH` makes every slice available inside any `Tengai` Mode, and `TengaiSolver` automatically indexes its theorems and statement axioms:

```bash
LEAN_PATH="/path/to/unpacked_slices:$(lake env printenv LEAN_PATH)" lake env lean Problem.lean
```

```lean
import Tengai.Modes.SurgicalRobotics
import TengaiData.Topic.AlgebraRingsLinear
import TengaiSolver
```

---

## 3. Executables & Verification Gates

Every change in CI passes all of the following deterministic gates (`-DwarningAsError=true`):

- **`tengai-canon` & `tengai-normalise`**: enforces and idempotently normalises the canonical statement rules in `conventions.toml`.
- **`tengai-audit`**: zero-trust kernel auditor (`trustLevel := 0`) verifying standard-axiom purity (`propext`, `Classical.choice`, `Quot.sound` only), banning `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`, running unused-hypothesis and vacuity probes, dumping deterministic Isnad IDs (`--isnad`), and batch-auditing all `tawatur/` alternate proof routes (`--routes-manifest`).
- **`TengaiSolver`**: proving-time library (`by tengai`, `by tengai?`, `#tengai_disprove`, `#tengai_lint_goal`, `#tengai_search`, `#tengai_blueprint`) kept strictly outside `Tengai` so `import Tengai` never imports `Lean`.
- **`tengai-replay`, `tengai-extinfo`, `tengai-typeinfo`, `tengai-init-sigs`, `tengai-lens-check` & `tools/toolchain_lens.py`**: kernel-checked `.olean` replay (`Environment.addDecl`), extension restoration, executable lens bridge checking, and stepped cross-toolchain projection (`tracks.toml`: `v4.37.1 -> v4.36.0 -> v4.35.0`).
- **`tools/tawatur_policy.py` & `tools/tengai_forge.py`**: parallel route compiler, two-speed Tawatur maturity gate (hard cap of `3` proofs per pillar, Jaccard `≥ 0.57`), footprint overlap inspector, and provenance-free pillar registration.
- **`tools/run_warrant.py`**: exports the full transitive closure via `lean4export` and verifies every declaration through OCaml [WARRANT](https://github.com/competemath/warrant).
- **`tools/check_layout.py` & `tools/release_guard.py`**: enforces acyclic cone boundaries (`cones.toml`), source safety, and the `0.x` release barrier (`release-guard.toml`).

Volatile experiments, drip agents, hypothesis calibration, and upstream provenance ledgers live in [Tenro](https://github.com/competemath/tenro).

Licence: Apache-2.0 (see `LICENSE`). Content promoted from Tengoku keeps its upstream licence and attribution in Tenro snapshots (`legal/LICENSES/`, `ATTRIBUTION.md`).
