# Prior work: what others already measure

Before building the meta-analysis, check what has been done. Three pieces
published in November 2026 overlap with TheoremMap.

## Lean Census (arXiv 2611.28430, Project Numina, 21 Nov 2026)

"A distributional analysis of AI-generated Lean code." Six libraries
compared with Mathlib: two human (CSLib, PhysLib) and four AI-written
(FormalFrontier, Tau Ceti, CSLib Frontier, Atlas). A library counts as
human-written "when people review every contribution", as AI-generated
"when AI systems write it with little or no line-by-line human review".
Code: github.com/project-numina/lean-census (no licence file found).

What they measure, per declaration, with no judge: inline claims (`have`,
`suffices`), tactic steps, statement and proof length in tokens, explicit
arguments, fan-in, text used exactly once, dependency height, instances,
private declarations.

Main findings (AI against human):

| | AI-written | Human-written |
|---|---|---|
| inline claims per theorem | 0.81 to 3.22 | 0.21 to 0.64 |
| median proof length (tokens) | 22 to 49 | 10 to 17 |
| instances | 0.8 to 3.2% | 5.4 to 10.7% |
| private declarations | 14 to 37% | 1 to 4% |

They say these "describe the libraries studied and do not estimate an
effect of authorship", that they "do not control for subject", and that
whether the statistics track quality "remains open". They exclude
single-theorem projects (FLT, Carleson, PFR and their AI equivalents) and
do not use matched pairs.

## Pruned or Rewritten? (arXiv 2611.38669, 28 Nov 2026)

Traces declarations across three versions of the RH proof. Only 0.18% of
the rewrite's declarations match the original: it was rewritten, not
pruned.

## lean-proof-xray (grh-lean issue #3)

Dependency map with no model, an AI-written story, and mechanical checks of
the story's structural claims, run on both editions of the RH rewrite. It
finds `star_inequality` carrying 93% of the compact edition.

## What this leaves to TheoremMap

Already covered by Lean Census, so not repeated as headline results: proof
length, inline `have` counts, tactic steps, fan-in, instances, private
declarations, dependency height. We cite them and, where useful, compute
the same statistic on our projects for comparison.

Not covered by anyone we found, so ours:

1. **Measured redundancy.** Not "proofs are longer", but how much of each
   proof can be removed while Lean still accepts the same statement, with
   seven gates and an independent checker (median cut 65 to 83% for AI
   proofs against 18% for human ones on the 40 longest proofs).
2. **Matched pairs.** The same theorem proved by AI and by people (IMO
   problems: AlphaProof, Seed-Prover, Aristotle against compfiles), which
   controls for subject, the confounder Lean Census names.
3. **Plan against code.** How often AI-written Lean proves something other
   than its blueprint says (Strong PNT: 117 of 616).
4. **What carries a proof.** Dominator spines and concept lenses: which
   results and ideas the main theorem rests on.
5. **Reliability of AI explanations.** Summary tests with controls and two
   judges.
