#!/usr/bin/env python3
"""check_layout.py - layout and source-safety rules of Tengai that Lean alone does not enforce (docs/design.md, ADR-0002, ADR-0004).

  cones.toml     every Tengai/<Topic>/ directory is a declared topic and every declared topic exists; declared parents exist and form no cycle;
                 a module imports only Lean core, its own topic and its declared parents (no `import Tengoku...`, ever: invariant I3);
                 a topic has at most `max_modules` modules; optional `maturity_threshold` is a positive integer (default 90).
  data/          `<id>.json`, exactly one per statement id: {"id", "name", "module"} (+ optional "tier", "topic"),
                 file named by id, valid isnad id, module is a file, valid tier in {"foundational", "landmark", "pillar"}.
                 Per-theorem upstream provenance (`promoted_from`, `source_id`, etc.) is banned here and lives in Tenro's ledger.
  tawatur/       `<id>/route.json` + `route-1.lean` .. `route-2.lean` (at most TWO alternate routes, so NEVER more than 3 total proofs
                 including the primary proof in Tengai/); Tengai.lean imports none of it.
  source-safety  scans Tengai/**/*.lean and tawatur/**/*.lean (comments/strings stripped) and bans soundness bypasses (`sorry`, `admit`,
                 `axiom`, `opaque`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `@[extern]`, `@[export]`, `partial`,
                 `set_option warningAsError false`, `set_option linter.* false`, `set_option autoImplicit true`, elaboration-time
                 `run_cmd`/`#eval`) and global (non-local, non-scoped) `notation`/`infix`/`macro`/`syntax`/`elab` pollution.

Prints one line per problem and exits 1 when there is any.
"""

from __future__ import annotations

import json
import re
import sys
import tomllib
from pathlib import Path

ID_RE = re.compile(r"[a-z0-9]{1,8}\.\d+h\d+v\.s\d+\.[0-9a-f]{12}")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)", re.M)
CORE = ("Init", "Std", "Lean")
VALID_TIERS = {"foundational", "landmark", "pillar"}
FORBIDDEN_DATA_KEYS = {"promoted_from", "source_id", "source_url", "provenance", "tengoku_source"}
MAX_ALTERNATE_ROUTES = 2  # primary proof in Tengai/ + at most 2 alternate routes in tawatur/ = 3 total proofs max

FORBIDDEN_SOURCE_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "custom axiom"),
    (r"\bopaque\b", "opaque declaration"),
    (r"\b(?:native_decide|bv_decide)\b", "compiler-trusted native_decide/bv_decide"),
    (r"\bunsafe\b", "unsafe declaration"),
    (r"implemented_by|@\[\s*extern\b|@\[\s*export\b|\bpartial\b", "extern/implemented_by/export/partial"),
    (
        r"\b(?:run_cmd|run_elab|run_meta|run_tac|initialize|builtin_initialize)\b|#eval\b|#exit\b|#reduce\b",
        "elaboration-time execution",
    ),
    (
        r"set_option\s+(?:warningAsError\s+false|linter\.\S+\s+false|autoImplicit\s+true)",
        "disabling compiler/linter checks",
    ),
    (
        r"(?m)^\s*(?!local\b)(?!scoped\b)(?:notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat)\b",
        "global notation/macro/syntax (must be `local` or `scoped`)",
    ),
]


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals while keeping line structure."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            if i < n:
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def topics_on_disk(root: Path) -> dict[str, list[Path]]:
    base = root / "Tengai"
    if not base.is_dir():
        return {}
    return {d.name: sorted(d.rglob("*.lean")) for d in sorted(base.iterdir()) if d.is_dir()}


def find_cycle(parents: dict[str, list[str]]) -> list[str] | None:
    state: dict[str, int] = {}
    stack: list[str] = []

    def visit(n: str) -> list[str] | None:
        state[n] = 1
        stack.append(n)
        for p in parents.get(n, []):
            if state.get(p) == 1:
                return [*stack[stack.index(p) :], p]
            if state.get(p) is None and (c := visit(p)):
                return c
        stack.pop()
        state[n] = 2
        return None

    for n in sorted(parents):
        if state.get(n) is None and (c := visit(n)):
            return c
    return None


def check_cones(root: Path) -> list[str]:
    problems: list[str] = []
    cfg_path = root / "cones.toml"
    declared = tomllib.loads(cfg_path.read_text(encoding="utf-8")).get("topic", {}) if cfg_path.is_file() else {}
    disk = topics_on_disk(root)
    for t in sorted(set(disk) - set(declared)):
        problems.append(f"cones: Tengai/{t}/ exists and cones.toml does not declare topic {t}")
    for t in sorted(set(declared) - set(disk)):
        problems.append(f"cones: topic {t} is declared and Tengai/{t}/ does not exist")
    for t, cfg in sorted(declared.items()):
        mt = cfg.get("maturity_threshold")
        if mt is not None and (not isinstance(mt, int) or isinstance(mt, bool) or mt < 1):
            problems.append(f"cones: topic {t} has invalid maturity_threshold {mt!r} (must be positive int)")
    parents = {t: list(v.get("parents", [])) for t, v in declared.items()}
    for t, ps in parents.items():
        problems += [f"cones: topic {t} names the parent {p}, which is not a declared topic" for p in ps if p not in declared]
    cycle = find_cycle({t: [p for p in ps if p in declared] for t, ps in parents.items()})
    if cycle:
        problems.append("cones: the parents form a cycle: " + " -> ".join(cycle))
    for t, files in disk.items():
        cap = declared.get(t, {}).get("max_modules")
        if cap is not None and len(files) > cap:
            problems.append(f"cones: topic {t} has {len(files)} modules, over its budget of {cap}")
        allowed = {t, *parents.get(t, [])}
        for f in files:
            for imp in IMPORT_RE.findall(strip_lean_comments_and_strings(f.read_text(encoding="utf-8"))):
                parts = imp.split(".")
                if parts[0] in CORE or imp == "Tengai":
                    continue
                if parts[0] == "Tengai" and len(parts) > 1 and parts[1] in allowed:
                    continue
                why = "Tengoku is never imported (I3)" if parts[0] == "Tengoku" else f"topic {t} may import only {sorted(allowed)}"
                problems.append(f"cones: {f.relative_to(root)} imports {imp}: {why}")
    return problems


def check_data(root: Path) -> list[str]:
    problems: list[str] = []
    for f in sorted((root / "data").glob("*.json")) if (root / "data").is_dir() else []:
        try:
            rec = json.loads(f.read_text(encoding="utf-8"))
        except ValueError:
            problems.append(f"data: {f.name} is not JSON")
            continue
        if not isinstance(rec, dict) or not {"id", "name", "module"} <= set(rec):
            problems.append(f"data: {f.name} needs id, name and module")
            continue
        if not ID_RE.fullmatch(str(rec["id"])):
            problems.append(f"data: {f.name}: {rec['id']!r} is not an isnad id")
        if f.stem != rec["id"]:
            problems.append(f"data: {f.name} is not named by its id {rec['id']}")
        if not (root / (str(rec["module"]).replace(".", "/") + ".lean")).is_file():
            problems.append(f"data: {f.name}: the module {rec['module']} is not a file")
        tier = rec.get("tier")
        if tier is not None and tier not in VALID_TIERS:
            problems.append(f"data: {f.name}: invalid tier {tier!r} (expected one of {sorted(VALID_TIERS)})")
        bad_keys = sorted(FORBIDDEN_DATA_KEYS & set(rec))
        if bad_keys:
            problems.append(
                f"data: {f.name}: forbidden provenance key(s) {bad_keys} "
                f"(per-theorem upstream lineage lives in competemath/tenro's ledger, not Tengai)"
            )
    return problems


def check_tawatur(root: Path) -> list[str]:
    problems: list[str] = []
    base = root / "tawatur"
    for d in sorted(p for p in base.iterdir() if p.is_dir()) if base.is_dir() else []:
        if not ID_RE.fullmatch(d.name):
            problems.append(f"tawatur: {d.name}/ is not named by an isnad id")
        if not (d / "route.json").is_file():
            problems.append(f"tawatur: {d.name}/ has no route.json")
        routes = sorted(p.name for p in d.glob("*.lean"))
        expected = [f"route-{i}.lean" for i in range(1, len(routes) + 1)]
        if not routes or len(routes) > MAX_ALTERNATE_ROUTES or routes != expected:
            problems.append(
                f"tawatur: {d.name}/ must hold route-1.lean .. route-{MAX_ALTERNATE_ROUTES}.lean "
                f"(at most two alternate routes, 3 total proofs including primary, without gaps): {routes}"
            )
    root_lean = root / "Tengai.lean"
    if root_lean.is_file():
        imps = IMPORT_RE.findall(strip_lean_comments_and_strings(root_lean.read_text(encoding="utf-8")))
        if any(i.split(".")[0].lower() == "tawatur" for i in imps):
            problems.append("tawatur: Tengai.lean imports the alternate routes: they stay out of the default import cone")
    return problems


def check_source_safety(root: Path) -> list[str]:
    """Hard-ban soundness bypasses and global syntax/notation leaks across Tengai/ and tawatur/."""
    problems: list[str] = []
    targets: list[Path] = []
    if (root / "Tengai.lean").is_file():
        targets.append(root / "Tengai.lean")
    for sub in ("Tengai", "tawatur"):
        d = root / sub
        if d.is_dir():
            targets.extend(sorted(d.rglob("*.lean")))
    for f in targets:
        cleaned = strip_lean_comments_and_strings(f.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_SOURCE_PATTERNS:
            m = re.search(pat, cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                problems.append(f"safety: {f.relative_to(root)}:{line_no} contains forbidden {label}")
    return problems


def main(argv: list[str] | None = None) -> int:
    root = Path(argv[0]) if argv else Path(".")
    problems = check_cones(root) + check_data(root) + check_tawatur(root) + check_source_safety(root)
    for p in problems:
        print(p)
    print(f"layout: {len(problems)} problem(s)" if problems else "layout: ok")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
