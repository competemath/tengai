# ADR-0002: statement identity, `data/`, and two-speed `tawatur`

- Status: accepted (2026-11-16; amended 2026-12-26 with empirical two-speed thresholds)

## Context

Tengoku's isnad v1 names a statement by the hash of its canonical elaborated form (`id`), plus name-blind `shape` and `vocab` hashes. Multi-channel scaling experiments (40 to 3,240 theorems, zero-AI kernel sweeps + 192 double-blinded proving trials) showed three sharp empirical facts:

1. **Premature multi-proof requirements hurt tiny areas:** below `~60–90` public theorems per topic cone, forcing multiple proofs per theorem crowds out basic cross-topic bridges.
2. **`2` independent cross-field proofs is the hard capability cliff once an area matures:** at `≥ 90` public theorems, single-bridge libraries stall at `60%` multi-step capacity while `2` independent proofs reaches `92%–100%`.
3. **Never more than `3` proofs, with `3` strongly encouraged for major pillars:** `3` independent proofs gives a Gold Pillar safety margin and consolidation priority for flagship theorems, while `> 3` adds zero proving lift and bloats maintenance. Auxiliary/plumbing lemmas should never be forced to carry alternate proofs.

## Decision

1. **Statement identity:** a statement is an isnad `id`. `data/<id>.json` holds the primary entry (`0%` structural duplicates) and its `"tier"` (`"foundational"`, `"landmark"`, or `"pillar"`).
2. **Hard ceiling of `3` total proofs:** `tawatur/<id>/` holds **at most two** alternate route files (`route-1.lean`, `route-2.lean`) plus `route.json`, which alongside the primary proof in `Tengai/<Topic>/` caps every theorem at **at most `3` total independent proofs** (never more than 3).
3. **Two-speed topic gate (`tools/tawatur_policy.py`):**
   - An **area** is a declared topic cone `Tengai/<Topic>/` in `cones.toml` (default `maturity_threshold = 90` public theorems; `Negative` excluded).
   - **Foundational stage (`< 90` public theorems):** routine foundational PRs merge with zero blocking multi-proof mandate. Any alternate routes that *are* submitted are still compiled and verified for kernel statement equality and divergence.
   - **Mature stage (`≥ 90` public theorems):** the topic must declare at least `max(3, 5%)` headline theorems (`landmark` or `pillar`). Every `landmark` and `pillar` MUST have **`≥ 2` genuinely independent proofs** (`verified_tawatur`). Auxiliary and basic 1-step `foundational` lemmas remain exempt.
   - **Gold Pillar (`3/3`) encouragement:** `pillar` theorems at `2/3` proofs receive explicit non-blocking encouragement (`ENCOURAGE_3RD_PROOF`) in CI scorecards and `3/3` Gold Pillars receive top priority during Tawatur consolidation (`consolidate_by_tawatur`).
4. **Zero-trust mechanical verification (`TengaiAudit.lean`):** routes stay out of `Tengai.lean` (zero import cost), but CI compiles every `tawatur/<id>/route-*.lean`, verifies `{propext, Classical.choice, Quot.sound}` only, enforces exact kernel `Expr` statement equality against the primary theorem, and measures `betaReduce`-stripped dependency-footprint Jaccard distance (`≥ 0.57`, calibrated in `competemath/tenro`). Padding with unused `have`s changes nothing.
5. **Eviction:** when a 4th independent route beats an existing triple, eviction keeps the 3-proof set maximizing minimum pairwise divergence, then compactness.
6. **No per-theorem upstream provenance in `Tengai`:** `data/<id>.json` carries only pure `Tengai` identity (`id`, `name`, `module`, `topic`, `tier`) and never upstream `Tengoku` links (`promoted_from`, `source_id`, etc. are rejected by `tools/check_layout.py`). Full statement lineage lives in `competemath/tenro`'s append-only ledger (`ledger/provenance.jsonl`); any future adapted Apache-2.0/MIT proof code is credited once in a repo-level `NOTICE` file.
