# Matched pairs: the same problem, different writers

Comparing whole libraries mixes up who wrote the proof with what it is
about (Lean Census names this as its main limit). Comparing proofs of the
same problem removes the subject.

Sizes are tokens (comments and layout ignored; the counter is calibrated
against ProofOptimizer's within 1%), counted from the source files. Graph
figures come from extracting each built project.

## IMO 2025: Seed-Prover, Aristotle (Harmonic) and people

The human solutions are from compfiles (P1 Yizheng Zhu; P3 Shahar
Blumentzvaig; P4 Joseph Myers and Markus Rydh; P5 Joseph Myers).

| Problem | People | Aristotle | Seed-Prover |
|---|---|---|---|
| P1 | 10,253 | 19,649 (1.9×) | 49,652 (4.8×) |
| P3 | 3,858 | 4,459 (1.2×) | 20,736 (5.4×) |
| P4 | 7,378 | 18,317 (2.5×) | 41,228 (5.6×) |
| P5 | 5,726 | 8,640 (1.5×) | 11,430 (2.0×) |

- People wrote the shortest proof of every problem; Aristotle came second
  every time; Seed-Prover was longest every time.
- Seed-Prover proves the same statement more than once: 31, 11, 36 and 4
  duplicated statements across P1, P3, P4, P5 (Aristotle 0 to 2, people 0).
- Structure: the human P1 has 171 declarations, 0.9 `have` steps per
  theorem and depth 16 (many small named lemmas); Seed-Prover's has 80
  declarations and 18.1 `have` steps per theorem (few large theorems).
  The human P3 is the exception: 4 theorems with many inline steps.
- Trust: Aristotle's P3 and P4 use `native_decide` (axiom
  `Lean.ofReduceBool`). Lean checks those steps by compiling and running
  code rather than by its kernel, so the proof trusts the compiler too.
  Seed-Prover's and the human proofs use only the three standard axioms.
- Compression (median cut of the longest proofs, failures counted as 0):
  Seed-Prover 83%, Aristotle 3%, people 0% (only 3 targets). Seed-Prover's
  length is mostly removable; Aristotle's is not.

## Putnam 2025: three AI provers (no human Lean solutions exist)

Seed-Prover 1.5 (11 of 12; no A5), AxiomProver (12/12), Numina's agent
(Claude Code with Lean tools, 12/12). AxiomProver's `sorry` occurrences are
only in its `problem.lean` statement files; solutions are counted from
`solution.lean`.

On the 11 problems all three solved, median tokens: Numina 7,721,
AxiomProver 10,183, Seed-Prover 13,777. Numina's is the shortest on 7,
AxiomProver's on 4, Seed-Prover's on none. The same problem can differ six
times over between AI writers (B1: 3,901 against 14,233).

Graph metrics on the same 11 problems (all three projects built and
extracted):

| | Seed-Prover 1.5 | AxiomProver | Numina agent |
|---|---|---|---|
| Duplicated statements / theorems | 69 / 483 (51 of them in B6) | 4 / 395 | 4 / 213 |
| Median declarations per problem | 28 | 32 | 15 |
| Median dependency depth | 6 | 7 | 3 |
| Median `have` steps per theorem | 11.2 | 6.0 | 14.2 |

- Seed-Prover repeats itself on Putnam as on IMO; the other two almost never
  do.
- Numina's agent writes few, long theorems (A1 is one theorem with 140
  `have` steps); AxiomProver splits work into more, smaller lemmas.
- None of the 35 Putnam proofs uses `native_decide`; all use only the three
  standard axioms.

## Caveats

Four IMO problems and eleven Putnam problems are small samples. Length is
not readability. The human IMO solutions were written after the
competition, with time to polish; the AI ones were produced under
competition conditions or soon after.

## Tactic profile (no model; `theoremmap/tactics.py`)

Automation share: tactic uses that are search procedures (simp, omega,
linarith, nlinarith, norm_num, aesop, decide, grind and similar) as a share
of all counted tactic uses.

| | Automation | Most used per 1,000 tokens |
|---|---|---|
| IMO: Seed-Prover | 51% | linarith 8.6, exact 5.6, omega 4.8, rw 4.6 |
| IMO: Aristotle | 56% | aesop 10.2, exact 9.4, norm_num 6.9, rw 5.8 |
| IMO: people | 33% | simp 11.2, rw 10.6, exact 6.0, intro 5.5 |
| Putnam: Seed-Prover 1.5 | 34% | exact 6.5, rw 5.9, linarith 3.1, intro 2.5 |
| Putnam: AxiomProver | 33% | rw 8.9, exact 7.0, simp 6.3, omega 4.0 |
| Putnam: Numina agent | 40% | rw 7.9, simp 6.1, exact 5.5, omega 4.9 |

On IMO the AI writers lean on automation more than people do. On Putnam the
three AI writers sit near the human IMO figure, so automation share alone
does not identify an AI writer. Confounder: the human files use Lean 4.37
(with `grind`); Seed-Prover's IMO set uses 4.14 and Aristotle's 4.20.

## miniCTX-v2: Seed-Prover against the original authors (545 theorems)

miniCTX-v2 (l3lab, public dataset) takes theorems from seven real Lean
projects (ConNF, FLT, HepLean, Seymour, Carleson, foundation, Mathlib) and
keeps each human proof. Seed-Prover published its proofs of 545 of them
(`Seed-Prover/SeedProver/miniCTX-v2`); every one matches a dataset entry.
Code: `theoremmap/minictx.py`, output `out/minictx-pairs.json`.

AI size: the published attempt section minus the theorem statement, so
helper lemmas count. Human size: the dataset's proof text. Same token
counter. Not re-checked in Lean.

- Median ratio AI/human 11× (quartiles 5.8× and 19×). The AI proof is
  shorter in 5 of 545.
- By project, median ratio: ConNF 6.4×, HepLean 6.8×, Seymour 9.3×,
  Carleson 9.8×, foundation 11.5×, Mathlib 13.8×, FLT 23×.
- Many human proofs are one step: 129 of 545 are five tokens or fewer
  (often `rfl`). Seed-Prover's median there is 37 tokens; 17 exceed 100
  (e.g. `ComplexShape.Embedding.op_boundaryLE_iff`: human `by rfl`,
  Seed-Prover 861 tokens over five helper lemmas).
- Where the human proof is 50 tokens or more (63 theorems) the median ratio
  is 5.5×, AI shorter in 4.
- 81 of 545 AI proofs still contain a search command (`exact?`, `apply?`,
  `rw?`, `simp?`). Lean accepts these when the search succeeds, but they
  re-run the search on every build and hide which lemma was used.
- Median 2 helper lemmas per AI proof (named `round1_…`).

What it suggests: in the projects' own context, where the authors know the
definitions, much of what people prove in one step (definitional unfolding,
an existing lemma) Seed-Prover proves from scratch. This matches its IMO
and Putnam pattern (long, repetitive) and its high compressibility (83%).
