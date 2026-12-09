"""Find declarations in Lean source without building it.

Used when only a lean4export dump is available (the RH release): the dump
has the dependency graph but no file positions or readable statements.

A line-based scanner: it tracks `namespace`/`section`/`end` to know the
current namespace, and records each top-level `theorem`/`lemma`/`def`/...
with the line range up to the next top-level command. This is a heuristic,
so callers check coverage against the names in the dump.
"""

from __future__ import annotations

import re
from pathlib import Path

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\s+([^\s:({\[⦃]+)"
)
TOP = re.compile(r"^(?:@\[|/--|/-!|theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|private|"
                 r"protected|noncomputable|namespace|section|end\b|open|variable|universe|set_option|"
                 r"attribute|notation|local|scoped|macro|syntax|example|#|import|mutual)")


def module_of(root: Path, path: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def scan_file(text: str) -> list[tuple[str, str, int, int]]:
    """(full name, keyword, start line, end line), 1-based, for one file."""
    out = []
    stack: list[tuple[str, list[str]]] = []  # ("ns"|"sec", components)
    lines = text.splitlines()
    starts = []
    for i, ln in enumerate(lines):
        if not ln or ln[0].isspace():
            continue
        if ln.startswith("namespace "):
            stack.append(("ns", ln.split()[1].split(".")))
        elif ln.startswith(("section", "noncomputable section")):
            stack.append(("sec", []))
        elif ln.startswith("end"):
            if stack:
                stack.pop()
        m = DECL.match(ln)
        if m:
            kw, name = m.groups()
            if kw == "instance" and name in ("(", "[", ":"):
                continue
            ns = [c for kind, comps in stack if kind == "ns" for c in comps]
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = ".".join(ns + [name])
            # doc comment and attributes directly above belong to it
            s = i
            while s > 0 and lines[s - 1].strip() and (lines[s - 1].startswith(("@[", "/--")) or lines[s - 1].rstrip().endswith("-/")):
                s -= 1
            starts.append((full.replace("«", "").replace("»", ""), kw, s, i))
    # a declaration ends before the next top-level command after its header
    tops = [i for i, ln in enumerate(lines) if ln and not ln[0].isspace() and TOP.match(ln)]
    import bisect
    for full, kw, s, head in starts:
        j = bisect.bisect_right(tops, head)
        end = tops[j] - 1 if j < len(tops) else len(lines) - 1
        while end > head and not lines[end].strip():
            end -= 1
        out.append((full, kw, s + 1, end + 1))
    return out


def index(root: Path) -> dict[str, tuple[str, str, int, int]]:
    """full name -> (module, keyword, start, end) for every .lean file under root."""
    out = {}
    for p in sorted(Path(root).rglob("*.lean")):
        mod = module_of(root, p)
        for full, kw, s, e in scan_file(p.read_text(errors="replace")):
            out.setdefault(full, (mod, kw, s, e))
    return out
