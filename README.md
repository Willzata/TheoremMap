# TheoremMap

Audit, compress and explain large AI-generated Lean 4 proofs.

AI provers now produce Lean proofs that pass the kernel but that no human has
read: thousands to millions of lines, no comments, duplicated lemmas, long
tactic scripts. Lean tells you the proof is *correct*. It does not tell you
what it *says*, how it works, or whether the statement means what its name
suggests. TheoremMap works backwards from the compiled proof to a map a
mathematician can read.

The design rule: **every output carries the strongest check available for it,
and says which check that was.** Facts read from the Lean environment are
exact. Rewritten proofs are re-checked by Lean behind strict gates. English
summaries cannot be checked by Lean, so they are scored by evals built to
catch hallucination, and are labelled as eval-passed, not verified.

## Targets

A ladder of real AI-generated proofs, all in or near number theory.

| | Target | Size | Lean | Why |
|---|---|---|---|---|
| 1 | [Erdős #1051](https://github.com/ByteDance-Seed/Seed-Prover/tree/main/SeedProver-1.5) by Seed-Prover 1.5 | 2.9k lines, 113 decls | v4.22.0 | Small, fully AI-written, readable statement |
| 2 | [Strong PNT](https://github.com/math-inc/strongpnt) by Math Inc's Gauss | 28k lines, ~1.1k decls | v4.21.0 | AI-written *and* has a human blueprint to score summaries against |
| 3 | [Alpöge's Riemann Hypothesis release](https://github.com/tamnd/riemann-lean) | 17.4M lines, ~1.06M decls | v4.33.1 | The final boss: kernel-checked, not yet understood by humans |

Targets are cloned to `~/prooflens-targets/` (outside the repo).

## Pipeline

### Stage 1: Extraction and audit (no LLM, exact)

`extractor/Extract.lean` loads a built project's environment and writes one
JSON record per declaration: kind, pretty-printed type, dependencies (with
compiler-generated `_proof_`/`match_` helpers folded into their parent),
axioms used, source lines, and two vacuity checks.

`theoremmap audit` then computes, with hand-written graph algorithms
(`theoremmap/graph.py`): topological order, cycle check (Tarjan), blast radius
(how many declarations depend on each one) and depth. It flags:

| Red | Amber |
|---|---|
| `sorry`, `depends_on_sorry` | `duplicate_statement` (same type proved twice) |
| `declared_axiom`, `nonstandard_axiom` | `uses_trivial_prop` |
| `native_decide` | `long_proof` (≥ 50 lines) |
| `implemented_by`, `unsafe`, `opaque` | |
| `trivial_prop` (a `Prop` definition that unfolds to `True`) | |
| `false_hypothesis` | |

`fixtures/` plants one of each problem in a small Lean project;
`fixtures/expected.json` lists the exact flags each declaration must get. The
test suite requires an exact match (100% recall and precision).

### Stage 2: Proof compression (Lean-checked)

`theoremmap compress <project> <graph.json>`. Duplicates are first tried with a
one-line proof that applies the earlier copy; long proofs go to the model,
which gets Lean's error back on failure (up to 3 attempts). Checks run in a
worker pool. See `learn/06-checking-a-rewrite.md`.

An LLM proposes a shorter proof for a long or duplicated declaration. A
rewrite is accepted only if all gates pass:

1. The elaborated type of the declaration is unchanged (compared as a Lean `Expr`, not as text).
2. Its axioms are a subset of the original's (no `sorry`, no new axioms, no `native_decide`).
3. No new declarations, no `set_option` that weakens checking, no `implemented_by`/`extern`/`unsafe`, no local instances or macros.
4. The whole project still builds, and an independent checker replays it (lean4checker or comparator).

### Stage 3: Bottom-up summaries (eval-scored)

`theoremmap summarize`, `theoremmap eval`, `theoremmap counterfeit`, `theoremmap gold`.

Walk the graph from the leaves up. Each declaration is summarised from its own
formal statement plus its direct dependencies' formal statements *and*
summaries. Output per declaration: a one-line intuition, the mathematical
idea, and the statement in LaTeX. A summary that fails an eval is regenerated,
and so are the summaries above it.

### Stage 4: Concept clusters

Group declarations into topics. Scored against the human blueprint chapters
for Strong PNT and the library structure for RH.

### GUI (later)

Interactive graph: nodes sized by blast radius, coloured by audit status,
with an inspector for summary, compression diff, and a chat limited to the
declaration and its dependencies.

## Hallucination evals

| Eval | What it catches | How it is scored |
|---|---|---|
| Ingredient check | Summary names a lemma or hypothesis the declaration does not use | Mechanical: every named item must be in the dependency set or binder list |
| Name-blind invariance | Model summarises from the name, not the code | Rename all project declarations to `lemma_0417`, strip comments, summarise again, compare |
| Counterfeit theorems | Model recites a famous result from memory | Declarations named like famous theorems but stating something else (or something vacuous) |
| Statement matching | Vague or wrong summaries | A judge sees the summary and one statement: the real one, a mutant (`≤`↔`<`, dropped hypothesis, `∀`↔`∃`), or the real one with another declaration's summary (control). Multiple choice was dropped: it passed its control 20/20, i.e. measured nothing |
| Back-translation | Wrong formal statement | Turn the summary's statement back into Lean and prove it equivalent to the original. A pass is a "statement-verified" badge |
| Blueprint gold | Summary quality on real mathematics | Strong PNT: compare with the human blueprint text for the same declaration |
| Hypothesis claims | Chat says a hypothesis is needed when it is not | Delete the hypothesis and recompile |
| Audit recall | Missed `sorry`/axiom/vacuity | Planted-fixture suite (already in `tests/`) |

## LLM access

There is no API budget yet. LLM calls run through the Claude Code
subscription: headless `claude -p` from scripts, or agents in the Claude Code
desktop app. Runs are rate-limited, so the pipeline caches every LLM result
by input hash and must resume after interruption.

## Learning notes

`learn/` holds plain-English notes on the mathematics and the algorithms,
written alongside the code. Start at [`learn/README.md`](learn/README.md).

## Usage

```sh
uv sync
uv run pytest                                   # graph + fixture tests (needs elan)
uv run theoremmap extract ~/prooflens-targets/erdos1051 Erdos1051 out/erdos1051.json
uv run theoremmap audit out/erdos1051.json --flagged
```

The target project must be built first (`lake exe cache get && lake build`).

## Status

- [x] Stage 1 extractor and audit, fixture suite
- [x] Erdős #1051 extracted and audited: 113 decls, standard axioms only, 8 pairs of duplicate lemmas, 13 proofs ≥ 50 lines
- [x] Strong PNT extracted and audited (26 s): 1,129 decls, standard axioms only, 43 groups of duplicate statements, 114 proofs ≥ 50 lines, 295 decls (3.8k lines) not used by `Strong_PNT`
- [x] Stage 2 gates: 7 gates, 10 hand-written cheating rewrites each rejected by the intended gate (`tests/test_gates.py`)
- [x] Stage 2 on Erdős #1051: 20 of 21 targets accepted, 978 → 224 proof lines, file 2,989 → 2,235 lines; whole module re-checked with all rewrites applied
- [x] Stage 3 summariser (parallel bottom-up) and evals, all with controls; results in `learn/07-testing-the-explanations.md`
  - Erdős: 113 summaries, 112 pass mechanical checks; statement matching 15/15 real, 30/30 mutants rejected, control 15/15
  - Counterfeits: 17/17 (judge control 17/17)
  - Strong PNT vs human blueprint: 12 same, 3 partly; the 3 are real blueprint/code differences; control 15/15 different
- [ ] Remove helper lemmas made unused by compression (needs a delete-declaration gate)
- [ ] Stage 3 on all of Strong PNT (1,129 declarations; spine-first)
- [ ] RH: build plan for 1M declarations (bitset blast radius does not scale; see `learn/03-graph-algorithms.md`)
- [ ] GUI
