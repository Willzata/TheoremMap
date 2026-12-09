"""prooflens command line.

  prooflens extract <lean-project-dir> <ModulePrefix> <out.json>
  prooflens audit <graph.json> [--flagged]
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

from .audit import audit, load_graph, summary

EXTRACTOR = Path(__file__).resolve().parent.parent / "extractor" / "Extract.lean"


def lake() -> str:
    return str(Path.home() / ".elan" / "bin" / "lake")


def extract(project: Path, prefix: str, out: Path) -> None:
    out = out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PATH=f"{Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    subprocess.run(
        [lake(), "env", "lean", "--run", str(EXTRACTOR), prefix, str(out)],
        cwd=project, env=env, check=True,
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="prooflens")
    sub = p.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("extract", help="dump the declaration graph of a built Lean project")
    e.add_argument("project", type=Path)
    e.add_argument("prefix")
    e.add_argument("out", type=Path)
    a = sub.add_parser("audit", help="flag sorry/axioms/duplicates and rank by blast radius")
    a.add_argument("graph", type=Path)
    a.add_argument("--flagged", action="store_true", help="also list every flagged declaration")
    args = p.parse_args(argv)

    if args.cmd == "extract":
        extract(args.project, args.prefix, args.out)
    elif args.cmd == "audit":
        r = audit(load_graph(args.graph))
        json.dump(summary(r), sys.stdout, indent=2)
        print()
        if args.flagged:
            for n in sorted(r.nodes, key=lambda n: -r.blast[n]):
                if r.flags[n]:
                    print(f"{r.status(n):5}  blast={r.blast[n]:<5} {n}: {', '.join(sorted(r.flags[n]))}")
    return 0
