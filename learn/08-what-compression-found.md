# What compression found

Three ways of making a proof shorter, all checked by the same Lean gates
(`06-checking-a-rewrite.md`):

1. **AI rewrite** (`theoremmap compress`): a model rewrites one long proof;
   Lean decides whether to keep it.
2. **Prune** (`theoremmap prune-project`): merge theorems with identical
   statements, then delete every declaration the main theorem no longer
   needs.
3. **Step deletion** (`theoremmap shrink`): no model. Delete one proof step
   at a time and keep the deletion if Lean still accepts the proof.

## Strong PNT (Math Inc's Gauss, 28,407 lines)

| Stage | Lines | Change |
|---|---|---|
| Original | 28,407 | |
| After AI rewrites (134 of 151 long or duplicate proofs) | 21,206 | −25% |
| After merging 26 duplicates and deleting 326 unused declarations | 17,432 | −39% overall |
| After retrying the 17 failed rewrites with 5 attempts (6 more accepted, 497 → 241 lines), then pruning again | 17,080 | −40% overall |
| After step-by-step compression of the 3 hardest proofs, then pruning again | 17,041 | −40.0% overall |

The final project was rebuilt from scratch, every changed file passed every
gate, and `Strong_PNT` has the same statement and only the three standard
axioms.

11 proofs still resist every attempt; they are the hardest targets left.

## IMO 2025 (Seed-Prover, 11,028 lines)

Before any AI rewriting: merging 46 duplicate theorems and deleting 10
declarations the problem theorems do not use takes it to 10,674 lines
(−3%), every gate passing and the project rebuilt. (Lean v4.14, so Mathlib
was built from source; the cache tool for that version does not run on
this macOS.)

AI rewrites (still running at the time of writing): 69 of the first 73
long proofs tried were accepted, 7,320 → 1,196 lines in those proofs
(−84%). Seed-Prover's IMO proofs are the most compressible seen so far.

## Erdős #1051 (Seed-Prover, 2,989 lines)

| Method | Proofs shortened | Lines in those proofs |
|---|---|---|
| AI rewrite | 20 of 21 targets | 978 → 224 |
| Step deletion, all 105 theorems | 35 | 1,511 → 1,389 |
| Step deletion on the 20 the AI rewrote | 11 | 869 → 810 (AI: 869 → 189) |

## What this says about AI-written proofs

Almost none of the length is dead code. Deleting steps one at a time
removes about 8%. The rest are steps that are each needed but are a long way
round: 40 lines of manual inequalities where one call to `nlinarith` or a
Mathlib lemma does the same job. Only a rewrite finds those.

At the scale of whole files the picture is different: a quarter to a third
of a project can be declarations the main theorem does not use at all, or
second copies of the same lemma. Strong PNT had 326 such declarations. In
the Riemann Hypothesis release, roughly a quarter of the 1.06M source
declarations are not needed by the main theorems (`05-riemann-hypothesis.md`).

## Three bugs the final build caught

Each was caught by rebuilding the whole pruned project, which is why that
check exists. None got into an accepted result.

1. **Duplicates that are not interchangeable.** Two theorems with the same
   statement, one taking `(a b : ℂ)` and the other `{a b : ℂ}`. Call sites
   written for one break with the other. Now only theorems whose printed
   statements are identical are merged.
2. **Names used only in tactic text.** `simp [conj_norm_eq_norm]` can name a
   lemma that the finished proof never uses, so the dependency graph says it
   is unused, but deleting it breaks compilation. Now any declaration still
   named in kept code is kept.
3. **Notation is a declaration too.** `local notation (name := z1) "ζ" => riemannZeta`
   creates a constant that no proof uses. Deleting its line broke every use
   of `ζ` in the file. Now only `theorem`, `def`, `lemma`, `instance` and
   similar are ever deleted.

## Stacking: step deletion after the AI rewrite (Erdős)

Step deletion run on the already compressed Erdős file (every result
through all gates, against the original statements):

| | Theorems shortened | Lines in those proofs |
|---|---|---|
| All 102 theorems of the compressed file | 30 | 773 → 701 |
| Of those, proofs the AI had rewritten | 6 | 131 → 122 |

So the AI's rewrites are nearly free of dead steps (7% more on 6 of 20),
and the passes add up: rewrite first, then delete steps, then prune. The
second pass removes 72 lines, about 3% of the compressed file.

## Human-written proofs compress far less (PrimeNumberTheoremAnd)

The same AI rewrite loop and the same seven gates, run on the 40 longest
proofs of PrimeNumberTheoremAnd, a project written by people. 34 of 40
rewrites were accepted, 5,965 → 4,174 lines, and every touched file passed
the whole-file check.

Per proof, comparing like with like (each project's 40 longest proofs,
failed rewrites counted as a 0% cut):

| Project | Written by | Median length | Accepted | Median cut |
|---|---|---|---|---|
| IMO 2025 | AI (Seed-Prover) | 113 lines | 40/40 | 83% |
| Strong PNT | AI (Gauss) | 133 lines | 36/40 | 65% |
| PrimeNumberTheoremAnd | people | 143 lines | 34/40 | 18% |

Over all accepted proofs of 10 lines or more, with a bootstrap 95%
interval for the median cut: IMO 82% (79–85%), Erdős 76% (74–82%),
Strong PNT 66% (65–69%), PrimeNumberTheoremAnd 21% (13–33%). The intervals
do not overlap.

Caveats: one human project; some of its code may itself have had AI help;
line counts measure length, not readability. ProofOptimizer reports 49% on
Seed-Prover's IMO proofs; that number is not yet on the same basis as ours.


## Step-by-step compression: the proofs whole rewrites could not shorten

After two rounds of whole-proof rewriting, 11 Strong PNT proofs were still
unchanged. 8 of them were 1–7-line duplicates, which cannot get shorter and
are merged by the prune step instead. The other 3 were long proofs made of
many steps. `theoremmap stepwise` shortens such a proof one step at a time
(every `have` or `calc` step ending in `:= by`), largest step first:

1. Try standard tactics on that step alone, with no model: `simp`,
   `linarith`, `nlinarith`, `positivity`, `gcongr` combinations, and Lean's
   own lemma search `exact?`.
2. If none works, show the model that step's exact goal and hypotheses (as
   Lean prints them) and ask for a short proof of that step only.

| Proof | Before | After | How |
|---|---|---|---|
| `Zeta1_Zeta_Expand` | 85 | 53 | a 31-line step became 6 lines written by the model from Lean's goal; two more steps closed by `simp_all` and `nlinarith` |
| `log_Deriv_Expansion_Zeta` | 58 | 55 | one step closed by `field_simp` |
| `lem_sumKdeltatlogt` | 34 | 32 | one step closed by `simp_all` |

All three pass every gate. Whole-proof rewriting had failed on each of them
8 times. One of the model's step proposals contained `sorry`; it was
rejected like any other failing candidate.

## An independent check of the final Strong PNT

The final project (17,041 lines) was built from scratch and checked with
`lean4checker` (v4.21.0, from the Lean developers), which replays every
declaration through the kernel again, separately from the build. All seven
modules pass, and `#print axioms Strong_PNT` lists only `propext`,
`Classical.choice` and `Quot.sound`.
