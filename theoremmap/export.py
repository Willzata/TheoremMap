"""Package a project's compressed Lean files for download.

The zip mirrors the project's own layout (`StrongPNT/PNT1_ComplexAnalysis.lean`,
...), so the files can be dropped into a clone of the original repository.
It also holds the diffs against the original, the check results, and a
README saying where the files go and how they were checked.
"""

from __future__ import annotations

import json
import zipfile
from pathlib import Path


def _lean_path(stem: str) -> str:
    """`StrongPNT.PNT1_ComplexAnalysis` -> `StrongPNT/PNT1_ComplexAnalysis.lean`."""
    stem = stem.removesuffix(".pruned")
    return stem.replace(".", "/") + ".lean"


def build(out_dir: Path, name: str, spec: dict, dest: Path) -> dict | None:
    src = out_dir / spec["dir"]
    if not src.exists():
        return None
    only = set(spec.get("only", []))
    leans = sorted(p for p in src.glob("*.lean") if not only or p.stem in only)
    if not leans:
        return None
    summary = json.loads((src / "summary.json").read_text()) if (src / "summary.json").exists() else {}
    files = []
    dest.mkdir(parents=True, exist_ok=True)
    zpath = dest / f"{name}-compressed.zip"
    with zipfile.ZipFile(zpath, "w", zipfile.ZIP_DEFLATED) as z:
        for p in leans:
            target = _lean_path(p.stem)
            z.write(p, f"{name}-compressed/{target}")
            files.append(target)
            diff = p.with_suffix(".diff")
            if diff.exists():
                z.write(diff, f"{name}-compressed/diffs/{p.stem.removesuffix('.pruned')}.diff")
        checks = {k: v for k, v in summary.items() if k not in ("sources", "original", "per_decl", "deleted", "merged")}
        if checks:
            z.writestr(f"{name}-compressed/CHECKS.json", json.dumps(checks, indent=1))
        z.writestr(f"{name}-compressed/README.md", f"""# {name}: compressed proof

{spec.get('note', '')}

Original project: {spec.get('repo', '')}

## Files

Replace these files in a clone of the original project (same Lean and
Mathlib versions), then run `lake build`:

{chr(10).join(f'- `{f}`' for f in files)}

`diffs/` shows every change against the original. `CHECKS.json` has the
check results.

## How every change was checked

A shortened proof was kept only if Lean confirmed, for that result:
it compiles; it proves exactly the same statement (compared as Lean's
internal expression); it uses no new axioms; it is still a theorem; it adds
no new declarations; Lean's kernel re-checks it from scratch; and no
forbidden command (`sorry`, `set_option`, `native_decide`, ...) was added.
Declarations were deleted only if nothing the main result needs uses them,
and the whole project was rebuilt afterwards.

Made with TheoremMap.
""")
    return {"zip": f"exports/{zpath.name}", "files": files, "note": spec.get("note", ""),
            "bytes": zpath.stat().st_size}
