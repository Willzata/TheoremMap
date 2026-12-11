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

## First results from the whole-proof graph (2026-12-09)

Input: the published export `solution.ndjson.zst` (7.7 GB, 61.6 GB unpacked,
checksum verified). `tools/export-graph` turned it into a dependency graph
in 10 minutes; `theoremmap export-audit` analysed it in 2 minutes.

| | count |
|---|---|
| Declarations in the export | 1,484,733 |
| From Lean core and Mathlib (names in Mathlib v4.33) | 214,549 |
| From the RH project | 1,270,184 |
| Project, excluding compiler-generated helpers | 804,632 (627k theorems, 167k definitions) |
| Axioms reached by each of the 5 target theorems | `propext`, `Classical.choice`, `Quot.sound` only |

For scale: all of Mathlib is 771k declarations. The RH project alone is
larger than Mathlib.

What these numbers mean, and what they do not:

- **Axioms.** No `sorry`, no extra axiom, no native code anywhere in the
  export. This only repeats what the official checkers already confirmed.
- **Unused code.** The export contains only what the 5 targets need, so
  every exported declaration is used by construction. Counting declaration
  keywords in the source (17.4M lines) gives about 1.06M declarations
  against 805k exported, so roughly a quarter of the source is not needed by
  the main theorems. This is a regex count and only approximate.
- **Trivially true definitions.** Exactly 10 project definitions have the
  value `True`, and all 10 are on the path to the main theorems. Example:

  ```lean
  abbrev GlobalTheory.Published.UnusedSlot72 : Prop := True
  ```

  used as the field `siegelEisensteinSimplePole : UnusedSlot72` in a
  structure that bundles published results. So a field named after a
  published theorem (a simple pole of a Siegel Eisenstein series) asks for
  `True`, and nothing is assumed there. This cannot make the final
  statement false; the kernel and the axiom check settle that. It does mean
  a reader cannot trust field and lemma names to say what is being used.
  This detector only catches the literal value `True`, not predicates that
  are always true for a less direct reason.
- **Where the weight is.** The most-used project declarations are basic
  structures (`Formalism.BasicNotions.D7` has 158k direct users). The
  largest proof terms are over 5M expression nodes
  (`GlobalTheory.HeightCounting.SideCopy.LamCopy.lam_copy`).


### Unused source, measured from the source itself

A scanner over the 175k source files (`theoremmap/leansource.py`) finds
1,050,386 declarations. 743,335 of them are in the export, i.e. needed by at
least one target. That leaves **307,051 declarations (29%) that no target
needs**. Names are matched as text, so private and renamed declarations add
some error, but the order of magnitude is clear.

### "Open literature statements" that are not assumed

The summaries of the top of the proof describe several theorems as
"assuming a bundle of open literature statements". The bundle is a structure
`UpperTheory.LiteratureTheorems.OpenLiteratureStatements` with three fields
named after published results (Caraiani's local-global duality, existence of
the local Langlands correspondence, Galois representations for polarized
pairs). The export graph shows one place that builds it,
`UpperTheory.FinalTheorems.everyCharacter_of_row`:

```lean
theorem everyCharacter_of_row (h : Row0b fun h rc => IsRecT h rc) : EveryCharacter :=
  every_character_of_literature_of_vWin ⟨h, recTExists, h⟩ (vwin_of_row h)
```

Two of the three "literature" fields are filled with the same hypothesis
`h` (a statement called `Row`), and the third with a theorem the project
proves (`recTExists`). Nothing from the literature is assumed: the names
describe what the authors had in mind, the content is one statement that
must be proved further down. It took three hops through the graph to see
this, which is the kind of question TheoremMap is for.


### A rewritten RH already exists: lsernau/grh-lean (read 2026-12-11)

`github.com/lsernau/grh-lean` is not a pruned copy of the release. Its
README calls it "a shorter rewriting of Levent Alpöge's Lean proof" that
"follows that proof's method; many steps are proved by other arguments".
It was written by Claude with Anthropic colleagues (Apache 2.0, Anthropic).

- Two editions proving the same five theorems: `grh-compact`, "about
  76,000 lines of code" (113,000 lines in all), and `grh`, "about 300,000
  lines of code" with "more than 20,000 declarations".
- Lean v4.35.0, Mathlib 56a00585. Only the three standard axioms. The
  compact edition was accepted by Comparator; the readable edition's export
  by the independent checkers nanoda, con-leche and con-ron.
- "A build takes one to two hours on 12 cores with 24 GB of memory."
- "No mathematician has read it through, and no paper comes with it."

What this means for TheoremMap: compressing the 17-million-line release
would at best repeat, less well, a reduction that has been done (by a
rewrite, not by pruning). The open problem it leaves is the one TheoremMap
is for: explaining the argument. The rewrite is small enough to build here
in hours and to summarise completely.


### The spine of the original release (dominator tree, 2026-12-11)

Breadth-first sampling from the main theorem mostly reaches wrappers and
data bundles, so it was withdrawn as an account of the proof. Instead: the
dominator tree of all 1.27M project results reachable from the five main
theorems, weighted by proof size. Result X dominates Y if every chain of
uses from the main theorem to Y passes through X; the weight under X is
the part of the proof that hangs on X alone.

| Share hanging on it | Result |
|---|---|
| 100% | `everyCharacter` (GRH for every Dirichlet character) |
| 79.5% | `everyCharacter_of_row` (from a statement called `Row`) |
| 69.2% | `every_character_of_literature_of_vWin` |
| 44.7% | `every_character_of_theta_integrals_local_matching` |
| 39.1% | `nonempty_hyps_definite_side_of_closed_bound` |

Shape: the top of the spine is thin routing (`allChi` carries 100% with a
2-node proof term) and the work is spread wide: the largest proofs have
50,000 to 220,000 terms but each carries under 1% on its own. Unlike the
76k rewrite (one step carrying 93%, per lean-proof-xray), no single junction
holds the original up.

The 150 results carrying at least 0.5% each, the 40 largest proofs above
0.2%, and the 1,375 definitions their statements mention (1,564 results)
were summarised bottom-up. The walkthrough built from them shows the
logical routing: `EveryCharacter` is the conclusion of conditional results
whose inputs are bundles of named "published" claims and project
statements (`ThetaIntegralsAgree`, `LocalMatching`, `CovolumeBoundOfX`,
`VWin`, `OpenLiteratureStatements`). Where those inputs are finally proved
lies below this spine.

### Compared with the independent account (nasqret.github.io/riemann-rev)

That account describes the 76k rewrite, not this release, in five stages.
Searching the 1,564 summaries of the release's spine for each:

| Stage in the independent account | Seen in the release's spine? |
|---|---|
| a one-sided bound, with Landau's positivity lemma | a "definite side" condition is central (39%); Landau is not named in any summary |
| about √x theta lifts | theta integrals and the Siegel-Weil formula appear (13 summaries); the √x count does not |
| a covolume bounded on both sides | yes: `CovolumeBoundOfX` and related results (13 summaries) |
| lower bound via the product formula for heights | heights are among the fifteen claims behind the covolume bound; "product formula" in 1 summary |
| twists chosen through Galois representations and Selmer groups | yes: Galois representations (29 summaries), Selmer-type statements (7), crystalline lattices (Bhatt-Scholze, Fontaine) in the heaviest proof |

So the release's spine contains the same ingredients as the independent
account of the rewrite, but at this depth it shows them as hypotheses being
routed, not as the analytic argument (the Landau step and the √x lifts are
not visible). That fits the finding that the rewrite "follows that proof's
method" but restructured it.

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
