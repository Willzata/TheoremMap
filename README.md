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
| + | [Seed-Prover IMO 2025](https://github.com/ByteDance-Seed/Seed-Prover/tree/main/SeedProver/imo2025) | 11k lines | v4.14.0 | More AI-written proofs of hard problems |
| + | [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | 2.8k decls | v4.36.0 | Human-written: a baseline for how much AI proofs compress |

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

A rewrite is accepted only if all seven gates pass (`theoremmap/verify.py`,
`extractor/Compare.lean`):

1. `scan`: no `sorry`, `set_option`, `native_decide`, `implemented_by`, `extern`, `unsafe`, macros, local instances or attributes added.
2. `compiles`: the module compiles with the rewrite.
3. `type_equal`: the elaborated type is unchanged (compared as a Lean `Expr`, not as text).
4. `is_theorem`: it is still a theorem.
5. `axioms_ok`: its axioms are a subset of the original's plus the three standard ones.
6. `no_new_decls`: no new declarations.
7. `replay_ok`: Lean's kernel re-checks the new declarations (`Environment.replay`).

The final compressed project is also replayed by `lean4checker`, an
independent kernel replay from the Lean developers (done for Strong PNT).

Two passes need no model: `theoremmap shrink` deletes proof steps Lean does
not need, and `theoremmap prune-project` merges duplicate theorems and
deletes declarations the main results no longer use, then rebuilds the whole
project.

### Stage 3: Bottom-up summaries (eval-scored)

`theoremmap summarize`, `theoremmap eval`, `theoremmap counterfeit`, `theoremmap gold`.

Walk the graph from the leaves up. Each declaration is summarised from its own
formal statement plus its direct dependencies' formal statements *and*
summaries. Output per declaration: a one-line intuition, the mathematical
idea, and the statement in LaTeX. Summaries that fail an eval are reported;
regenerating them (and the summaries above them) is planned, not built.

### Stage 4: Concept clusters

`theoremmap cluster`: Louvain community detection on the dependency graph
(written by hand in `graph.py`), then one model call names each group from
its members' summaries. Scored against the Strong PNT blueprint: NMI 0.71
against its 15 sections (shuffled control 0.09).

### Web viewer

`theoremmap gui <graph>` bundles everything for `web/` (`npm run dev`).

- **Outline** (default): an AI walkthrough of the proof (`theoremmap story`,
  citations checked), topics, then the main result as a card you expand into
  what it rests on; routine lemmas folded away; plain-English search.
- **Map**: the whole graph in rows by depth. Hover lights up what a result
  uses (blue) and what uses it (orange); size by impact; colour by audit
  status or topic; zoomed out, one box per topic. Details panel with the
  summary, blueprint statement, and compressed proof beside the original.

## Hallucination evals

| Eval | What it catches | How it is scored |
|---|---|---|
| Ingredient check | Summary names a lemma or hypothesis the declaration does not use | Mechanical: every named item must be in the dependency set or binder list |
| Name-blind invariance | Model summarises from the name, not the code | Rename all project declarations to `lemma_0417`, strip comments, summarise again, compare |
| Counterfeit theorems | Model recites a famous result from memory | Declarations named like famous theorems but stating something else (or something vacuous) |
| Statement matching | Vague or wrong summaries | A judge sees the summary and one statement: the real one, a mutant (`≤`↔`<`, dropped hypothesis, `∀`↔`∃`), or the real one with another declaration's summary (control). Multiple choice was dropped: it passed its control 20/20, i.e. measured nothing |
| Back-translation (planned) | Wrong formal statement | Turn the summary's statement back into Lean and prove it equivalent to the original. A pass is a "statement-verified" badge |
| Blueprint gold | Summary quality on real mathematics | Strong PNT: compare with the human blueprint text for the same declaration |
| Hypothesis claims (planned) | Chat says a hypothesis is needed when it is not | Delete the hypothesis and recompile |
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
uv run pytest                                   # needs elan for the Lean tests
uv run theoremmap usage                         # subscription usage, both windows
uv run theoremmap extract ~/prooflens-targets/erdos1051 Erdos1051 out/erdos1051.json
uv run theoremmap audit out/erdos1051.json --flagged
uv run theoremmap compress ~/prooflens-targets/erdos1051 out/erdos1051.json
uv run theoremmap prune-project <project> <Prefix> out/<name>-compress --keep <MainTheorem> --out out/<name>-pruned
uv run theoremmap shrink <project> out/<name>.json          # step deletion, no model
uv run theoremmap summarize <project> out/<name>.json
uv run theoremmap eval <project> out/<name>.json
uv run theoremmap story out/<name>.json && uv run theoremmap cluster out/<name>.json
uv run theoremmap gui out/<name>.json --project <project>   # then: cd web && npm run dev
```

For a project that cannot be built locally but has a lean4export dump (RH):
`tools/export-graph` (Rust) turns the dump into a graph, `theoremmap
export-audit` audits it, and `bigexport.subset` with `leansource.index`
builds a graph of the top of the proof in the same format as the others.

The target project must be built first (`lake exe cache get && lake build`).

## Results so far

| Target | Compression (every result passes all gates) | Summaries and evals |
|---|---|---|
| Erdős #1051 | AI rewrites: 20/21 long proofs, 978 → 224 lines. Step deletion alone: −8%. Prune: 10 declarations | 113 summaries; statement matching 15/15, mutants 30/30, control 15/15 |
| Strong PNT | 28,407 → 17,041 lines (−40%): AI rewrites (140 of 151 targets), step-by-step compression of the 3 hardest, 26 duplicates merged, 327 unused declarations deleted; rebuilt and passed lean4checker | 834 summaries; matching 29/29, mutants 52/56, control 29/29; mechanical 799/834 |
| IMO 2025 | Duplicates merged and unused deleted: 11,028 → 10,674 lines. AI rewrites in progress: 97 of 103 accepted, 7,395 → 1,234 lines in those proofs | Not started |
| PrimeNumberTheoremAnd (human-written) | 40 longest proofs: 34 accepted, 5,965 → 4,174 lines; median cut per proof 18%, against 65–83% for the AI-written projects | Not started; audit: 9 `sorry`, 552 `native_decide` |
| RH | 29% of source declarations (307k of 1.05M) not needed by any target; only standard axioms | Top 5,000 declarations in progress |

Other findings, with details in `learn/`:

- Blueprint drift on Strong PNT: 616 statements compared, controls included
  (`07`). One false alarm traced to Lean's printer hiding numeral types; the
  extractor now prints them.
- AI-proof bloat is mostly long-but-needed steps, not dead steps (`08`).
- RH: 10 definitions equal to `True` on the path to the main theorems; a
  structure of "open literature statements" is filled with one internal
  statement used twice (`05`).

## Status

[ROADMAP.md](ROADMAP.md) is the checklist: every item of the original plan
and of this README, with what is done, running, blocked or not started.
