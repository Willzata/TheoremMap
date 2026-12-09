# The final boss: the Lean release for the Riemann Hypothesis

Status as of 2026-12-09. These are second-hand reports; read the sources.

## What happened

- **2026-11-20:** Levent Alpöge released a Lean 4 library that proves Mathlib's
  `RiemannHypothesis`, and also GRH for Dirichlet L-functions. He says he built
  it with an internal version of Claude. His only written account is a short
  note (alpo.ge/remark.pdf).
- **2026-11-21:** the Lean FRO and the Mathlib Initiative posted a statement
  certifying the statement and the proof. The proof was replayed by several
  independent kernels. The statement was pinned by a file that imports only
  Mathlib, compared against the proved theorem with `comparator`.
- Main theorem axioms reported: `propext`, `Classical.choice`, `Quot.sound`.

## Size

| | |
|---|---|
| Lines | about 17.4 million |
| Files (modules) | 175,187 |
| Declarations | about 1.06 million (784k theorems, 213k defs) |
| Comments | none |
| Toolchain | Lean v4.33.1, one pinned Mathlib commit |
| Longest import chain | 203 modules |

The library names (`AbelianVarietyTheory`, `AutomorphicArithmetic`,
`ThetaCorrespondence`, `EtaleCohomology`, …) point at the Langlands programme
and theta correspondences, not at classical analytic number theory.

## The top of the proof (from tamnd/riemann-lean `docs/STRUCTURE.md`)

1. `riemannHypothesis : RiemannHypothesis := rhOfAll`
2. `rhOfAll` follows from: every Dirichlet L-function L(s, χ) is non-zero
   when Re(s) > 1/2 (except the pole of ζ at s = 1).
3. For ζ, the functional equation reflects this to the left half of the
   strip, giving "all zeros on Re(s) = 1/2". This part uses Mathlib only.
4. The non-vanishing for every character comes from a long chain through
   automorphic forms and theta lifts.

So the whole difficulty is in step 4, which is about 1M declarations.

## What is checked, and what is not

Checked by machine: the proof term is valid, and the statement is Mathlib's.

Not settled:
- **Nobody understands it yet.** The Lean blog asks the community to "help
  explain the new ideas". This is exactly the gap TheoremMap is for.
- **The vacuous-witness objection.** A paper by J. L. Nielsen argues that the
  formalisation relies on vacuously true witnesses. Another paper's title asks
  "Does a trivially true predicate invalidate a kernel-checked proof?". The
  usual answer is that if the *final* statement is Mathlib's RH and the kernel
  accepts it, internal definitions cannot make it false. But a predicate that
  is always `True` would mean some intermediate "theorem" says nothing, so the
  real argument lives somewhere else. Finding where it actually lives is a
  question about the graph.

## What TheoremMap can contribute

- `trivial_prop` and `uses_trivial_prop` flags already detect the simplest
  form of vacuous predicate. Running them across 213k definitions is a direct,
  checkable answer to part of the objection.
- Blast radius shows which of the ~1M declarations the main theorem actually
  rests on, and which are scaffolding.
- Bottom-up summaries give the first map of the argument, scored by the same
  evals as the smaller targets.

## Practical problems

- **Building:** this Mac has 18 cores and 36 GB of RAM. The repo's estimate is
  2–6 GB per Lean process and 2–4 days on 8 cores. A local build might work
  with few parallel jobs but would take days. A rented large machine is
  faster.
- **Extraction:** loading 1M declarations in one process needs a lot of
  memory; the extractor may need to work module by module.
- **Graph algorithms:** see the scaling note in `03-graph-algorithms.md`.

## Sources

- [Lean community blog: Lean verification of the Riemann Hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- [tamnd/riemann-lean: mirror of the release, with structure and build notes](https://github.com/tamnd/riemann-lean)
- [dev.to: what the checkers actually check](https://dev.to/axrisi/riemann-hypothesis-lean-proof-what-the-checkers-actually-check-31i6)
- [arXiv 2611.37492: independent build and dependency audit ("trivially true predicate")](https://arxiv.org/pdf/2611.37492)
- [arXiv 2611.39024: reproduction on AArch64](https://arxiv.org/pdf/2611.39024)
- [arXiv 2611.37167: "Not used elsewhere" is not "unused"](https://arxiv.org/pdf/2611.37167)
