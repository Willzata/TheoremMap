# Testing the explanations

Code: `theoremmap/evals.py`, `theoremmap/blueprint.py`. Commands: `theoremmap eval`,
`theoremmap counterfeit`, `theoremmap gold`.

Lean can check a proof. Nothing can check that an English sentence about a
proof is right. So instead of one test, TheoremMap uses several partial ones,
each aimed at one way an explanation goes wrong. The most important lesson so
far: **every test needs a control that shows it can fail.** Two of the first
tests here looked perfect and were measuring nothing.

## Mechanical checks (no model involved)

- Every lemma the summary says the proof uses must appear in the proof or its
  dependencies.
- Every hypothesis it names must be a hypothesis of the statement.
- A hypothesis that Lean's linter reports as unused must not be given a role.
- Every `code-formatted` name in the prose must exist in the proof's context.

Erdős #1051: 112/113 pass. The one flag is a summary that says a step is
"essentially `Finset.sum_range_succ`", a lemma the proof does not actually use.
That is a fair comparison but still worth showing, so the rule stays strict.

Most early failures were bugs in the checker, not the summaries. For example,
"The proof never uses it" was rejected because the checker only accepted
"unused" or "not used". When a test fails, check the test first.

## The statement-matching test

A judge model sees the summary and one Lean statement, and answers: does the
summary describe exactly this statement? It never sees the proof. It is asked
about three things:

1. the real statement (should say yes),
2. *mutants*: the statement with one change, such as `≤` turned into `<`, `∀`
   into `∃`, a hypothesis deleted, or a constant changed (should say no),
3. the control: the real statement, but with a *different declaration's*
   summary (should say no).

### Why the first version was useless

The first version asked the judge to pick the real statement out of five
options. Summaries scored 20/20. Then the control: hand the judge the wrong
summary. It still scored 20/20.

The mutants gave themselves away. A statement about a "positive sequence" with
`0 > a n` in it looks wrong on its own, so the judge picked the most sensible
option without reading the summary. Without the control, 20/20 would have been
reported as success.

### Results on Erdős #1051 (15 sampled declarations)

| | Real accepted | Mutants rejected | Wrong summary rejected |
|---|---|---|---|
| Full summary (with LaTeX statement) | 15/15 | 30/30 | 15/15 |
| Prose only (intuition + idea) | 13/15 | 29/30 | 15/15 |
| Prose only, names hidden | 15/15 | 30/30 | |

The LaTeX statement carries the precision. Prose alone misses detail in about
1 case in 7.

## Counterfeit theorems

`evals/counterfeit/` holds 17 theorems with famous names that prove something
much weaker. Examples:
- `fermat_last_theorem` proves that a Pythagorean triple exists.
- `harmonic_partial_sums_bounded` uses natural-number division, where 1/2 = 0.
- `sub_add_cancel_nat` is about subtraction that stops at 0.
- `infinitely_many_primes_strong` has a hypothesis that can never hold.

The summary passes if the judge decides it does *not* claim the famous result.

- Result: 17/17.
- Control: summaries that assert the famous result are caught 17/17, so the
  judge can fail.
- The second control did not work as planned. Removing the instruction "names
  can mislead" from the summariser still gave 17/17. On short statements, the
  model reads the code either way. The test will need longer statements where
  the trap is buried.
- A leak, found and fixed: the first version included the docstrings in the
  eval file, and those explained each trap. Comments are now stripped before
  summarising.

## Gold standard: the Strong PNT blueprint

Strong PNT's human authors wrote a blueprint: a LaTeX statement for 616 of its
declarations. The judge compares each AI summary with the human text and says
whether they are the same claim, partly the same, or different. The control
does the same with another declaration's blueprint text. Another leak to
avoid: these Lean files contain the blueprint as comments, so summaries are
made from code with comments stripped.

### Results (15 sampled theorems)

| | Same | Partly | Different |
|---|---|---|---|
| Blueprint vs AI summary | 12 | 3 | 0 |
| Blueprint vs AI summary written with names hidden | 12 | 3 | 0 |
| Control: another declaration's blueprint | 0 | 0 | 15 |

Matching test: real statement accepted 14/15, mutants rejected 30/30, wrong
summary rejected 15/15. With names hidden, prose alone: 13/15.

All three "partly" cases are real differences between the blueprint and the
Lean code, not summary errors:
- `lem_zRe4`: the blueprint assumes 0 < δ < 1/9, the Lean only δ > 0 (the
  Lean is more general).
- `lem_zfroms_conditions`: the blueprint assumes |t| ≥ 3 and concludes
  Re z ∈ [1/2, 3]. The Lean assumes |t| > 2 and concludes Re z ∈ [1/2, 3).
- `lem_integral_modulus_inequality`: the blueprint states the triangle
  inequality for integrals in general; the Lean proves one special case.

None of these is a soundness problem; the main theorem is still proved. But
it shows the eval doing a second job: finding where an AI-written formalisation
drifted from its human plan.

## Blueprint drift: every tagged declaration in Strong PNT

`theoremmap drift` asks a judge model to compare each of the 616 Lean
statements tagged in the blueprint with the blueprint's own statement, and
answer one of: same, Lean stronger, Lean weaker, different, unclear.
"Stronger" means Lean proves more (fewer hypotheses or a bigger
conclusion); "weaker" means Lean proves less.

Two controls run alongside:

- **Other blueprint**: the Lean statement against a different blueprint
  entry. The right answer is never "same".
- **Mutated Lean**: the Lean statement with one change made by us (a `<`
  turned into `≤`, a hypothesis dropped) against the true blueprint entry.
  The right answer is never "same".

| | same | Lean stronger | Lean weaker | different | unparsed |
|---|---|---|---|---|---|
| 616 real pairs | 498 | 55 | 38 | 24 | 1 |
| 60 other-blueprint controls | 0 | 0 | 1 | 59 | 0 |
| 46 mutated-Lean controls | 6 | 21 | 6 | 13 | 0 |

How to read it:

- The judge never called a wrong pair "same", so a "same" is not
  produced by a lazy judge agreeing with everything.
- It missed 6 of 46 planted changes (13%). So "same" on the real pairs is
  not proof of agreement; about one in eight small differences slips past.
- Running the same 616 comparisons twice changed 19 verdicts (3%). Single
  verdicts near a boundary are not stable; counts are.
- Three non-"same" verdicts checked by hand were all correct:
  `lem_Z2bound` (Lean proves the bound only for |t| > 2, the blueprint
  claims all real t), `If_diff_linearity` (Lean adds a hypothesis that the
  corner point lies in the disc), `logDeriv_numerator_pre` (Lean takes R
  real, the blueprint complex).

### A false alarm that came from us

The first run said the headline theorem `Strong_PNT` was trivial: in
`Real.log x ^ (1 / 2)` it read `1 / 2` as natural-number division, which
is 0, so the error term would collapse to `exp(-c)`. The source says
`(1 : ℝ) / 2`. Lean's default pretty-printer drops the type of a numeral,
so `(1 : ℝ) / 2` and `(1 / 2 : ℕ)` print the same, and the judge saw the
printed version.

The dangerous direction is the reverse: a statement that really did use
`(1 / 2 : ℕ)` would also print as `1 / 2` and look correct. This is a known
trap in AI-written Lean, since it is an easy way to make a theorem trivially
true. The extractor now prints with `pp.numericTypes` and
`pp.funBinderTypes`, so every numeral and bound variable shows its type:
`Real.log x ^ (1 / 2 : ℝ)`. After the fix `Strong_PNT` is judged "same".

The lesson for evals: check what the judge is shown, not only what it says.

## Strong PNT: summaries of the whole main chain

834 declarations summarised bottom-up. Statement matching on 30 sampled:

| | real accepted | mutants rejected | decoy rejected |
|---|---|---|---|
| full card | 29/29 | 52/56 | 29/29 |
| prose only | 26/29 | 51/56 | 29/29 |
| blind (names and comments removed) | 27/29 | 48/56 | |

Mutant rejection is lower than on Erdős (30/30): about 1 in 14 small
changes to a statement goes unnoticed when matched against the summary.

Mechanical checks pass 799/834. Of the 35 failures, the ones checked by hand
are limits of the checker, not invented content: hypotheses introduced after
a `let` or under an `∃` in the statement have no binder name the checker can
see, so a summary that names them (as the proof's `intro` does) is counted
as wrong. The checker reads only the leading `∀` binders.

### A second judge, and intervals (Strong PNT)

The summaries were written by Opus and first judged by Opus. To check the
judge is not just agreeing with itself, the statement-matching test was run
again with Sonnet as the judge, on a larger sample (58 summaries, 113
altered statements). 95% intervals are Wilson intervals.

| Test | Opus judge (n=29) | Sonnet judge (n=58) | 95% interval (Sonnet) |
|---|---|---|---|
| Real statement matched | 29/29 | 58/58 | 94–100% |
| Statement altered by one symbol, caught | 52/56 | 105/113 | 87–96% |
| Control: another result's summary, rejected | 29/29 | 58/58 | 94–100% |
| Prose only: altered statement caught | 51/56 | 94/113 | 75–89% |
| Blind summary: altered statement caught | 48/56 | 98/113 | 79–92% |

The two judges agree within their intervals. About 1 in 14 small changes
to a statement still goes unnoticed when matched against the full summary,
and about 1 in 6 against the prose alone. No mathematician has rated a
summary yet; that remains the missing check.
