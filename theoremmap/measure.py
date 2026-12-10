"""Proof length in tokens, to compare with ProofOptimizer (arXiv 2510.15700),
which counts tokens from a Lean tokenizer, ignoring comments and line breaks.

Ours is a lexical approximation of that tokenizer: identifiers (with dots
and primes), numbers, strings, and each operator or bracket. Long names
count once, like theirs.
"""

from __future__ import annotations

import re

from .verify import split_decl

TOKEN = re.compile(
    r'"(?:\\.|[^"\\])*"'                       # string literal
    r"|[^\W\d][\w'.₀-₉ₐ-ₜ!?]*"                  # identifier, dotted name
    r"|\d+(?:\.\d+)?"                          # number
    r"|:=|<;>|<\|>|\|>\.|=>|->|<-|<=|>=|!=|\.\.|::"
    r"|\S"                                     # any other single symbol
)


def strip_comments(text: str) -> str:
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def tokens(text: str) -> int:
    return len(TOKEN.findall(strip_comments(text)))


def proof_tokens(source: str, ranges: list[tuple[int, int]]) -> int:
    """Tokens in the proof bodies (after `:=`) of the declarations at the
    given 1-based line ranges."""
    lines = source.splitlines(keepends=True)
    total = 0
    for s, e in ranges:
        parts = split_decl("".join(lines[s - 1 : e]))
        if parts:
            total += tokens(parts[1])
    return total
