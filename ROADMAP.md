# Roadmap

Every item from the original plan (the first README) and from the current
README, with what is done. The README describes how things work; this file
is the checklist.

✅ done · 🔄 running · ⚠️ blocked · ❌ not started · † built but not yet
checked in a browser.

## Stage 1: Extract the proof's structure

- ✅ Dependency graph of every `def`, `lemma`, `theorem` (`theoremmap extract`)
- ✅ Exact Lean statement and proof per declaration
- ✅ Line count, blast radius (what breaks if it is wrong), depth
- ✅ Audit flags: `sorry`, custom axioms, `native_decide`, trivially true
  statements, false hypotheses, duplicate statements, long proofs
- ❌ Tactic count per declaration
- ❌ Compile time per declaration
- ❌ Flag non-standard imports

## Stage 2: Compress proofs, Lean checks every rewrite

- ✅ AI rewrite loop (`theoremmap compress`), 7 gates instead of "compiles
  with no sorry": same statement, same kind, same axioms, no new
  declarations, kernel replay, text scan
- ✅ Kernel replay of rewritten declarations (`Environment.replay`)
- ✅ Independent checker on the final result: lean4checker, all 7 Strong PNT modules pass (other projects: not yet)
- ✅ Dead steps removed without AI (`theoremmap shrink`)
- ✅ Duplicate lemmas merged and unused declarations deleted, across a whole
  project, with a full rebuild (`theoremmap prune-project`)
- ✅ Gate checker on Lean 4.14, 4.21, 4.22, 4.33 and 4.36
- ✅ Step-by-step compression for long proofs (`theoremmap stepwise`)

## Stage 3: Bottom-up summaries

- ✅ Intuition, proof idea, LaTeX statement, ingredients, hypotheses
- ✅ Hallucination evals with controls (statement matching, blind
  summaries, counterfeits, blueprint gold, mechanical checks)
- ❌ Back-translation eval: summary → Lean statement → proved equivalent
- ❌ Hypothesis-claims eval: delete a hypothesis and recompile
- ❌ Regenerate summaries that fail an eval, and the summaries above them
- ❌ Reduce cost before going deeper into RH: cheaper model for routine
  declarations, template lines for structure fields and one-line wrappers,
  summarise on demand from the viewer

## Stage 4: Topics

- ✅ Graph-based topics, named by AI (`theoremmap cluster`); checked against
  the Strong PNT blueprint: NMI 0.71 vs sections (random 0.09)

## Web viewer

- ✅ Graph canvas with side panel
- ✅ Colour by audit status or topic; size by impact
- ✅ Hover: what it uses (blue), what uses it (orange) †
- ✅ Zoom levels: topics when zoomed out † (macro), results (meso)
- ❌ Zoom into a proof's `have` steps (micro)
- ✅ Outline view with an AI walkthrough of the proof, citations checked
- ✅ Plain-English search (outline) †
- ❌ Search by Lean type or signature
- ❌ Filter toggles: hide boilerplate coercions, show only custom
  definitions, show compressed only
- ✅ Progress bar: summarised and compressed † · ❌ human-review tracking
- ✅ Details: summary, LaTeX, clickable ingredients
- ✅ Proof shown as written, with a "Compressed" button that greys out and
  strikes through cut lines and highlights new ones †
- ✅ "What you are looking at": plain-English explanation of the four steps,
  with this proof's numbers †
- ✅ Map layout wraps long rows (Strong PNT was 105,000 px wide); zoom no
  longer re-renders every frame †
- ❌ Details as tabs (Intuition / Diff / Ask)
- ✅ Download the compressed proof (zip in the project's own layout, with diffs, checks and a README) and a copy button on every compressed proof · ❌ open a pull request from it
- ❌ "Ask this lemma": chat limited to the declaration and its dependencies

## Targets

| Proof | Map | Compressed | Summarised |
|---|---|---|---|
| Erdős #1051 (Seed-Prover) | ✅ | ✅ 978 → 224 lines in rewritten proofs | ✅ |
| Strong PNT (Math Inc) | ✅ | ✅ 28,407 → 17,041 lines (−40%), lean4checker passes | ✅ |
| IMO 2025 (Seed-Prover) | ✅ | ⏸ 99 of 103 accepted, 7,487 → 1,216 lines (paused) | ❌ |
| PrimeNumberTheoremAnd (human) | ✅ | ✅ sample of 40: median cut 18% | ❌ |
| Riemann Hypothesis (Alpöge) | ✅ whole proof, audit | ❌ needs a local build (multi-day) | ⏸ top 5,000: 4,657 done (paused) |

## From the external review (2026-12-10)

- ❌ Same-basis IMO number (whole files, comparable with ProofOptimizer's 49%)
- ✅ Human baseline: 40 longest PrimeNumberTheoremAnd proofs, median cut 18% vs 65–83% for AI proofs (learn/08)
- ✅ Report card per proof as the first screen; check badge on every card
- ✅ Confidence intervals (Wilson) on eval rates; a second judge (Sonnet,
  n=58) agrees with the first · ❌ hand-check more drift verdicts; a
  mathematician rates a sample
- ✅ Step-by-step compression for hard proofs (`theoremmap/stepwise.py`):
  the 3 long Strong PNT proofs whole rewrites could not shorten now pass
  (85 → 53, 58 → 55, 34 → 32)
- ❌ Read lsernau/grh-lean (reported 112,827-line condensed RH) before any
  RH compression claim; answer "Not used elsewhere is not unused" (2611.37167)
- ❌ Visuals: treemap of RH coloured by deleted/merged/shortened/unchanged;
  topic map by depth with the walkthrough's spine; human vs AI dot plot;
  one before/after animation; a page of our own eval failures
- ❌ Hosting and an upstream PR (the user's decision)
- ✅ Blank Strong PNT page (newline crash) fixed; RH walkthrough and RH evals
  fixed in code, regenerate when the RH summaries finish

## Web UI cleanup (to do)

Goal: someone opens the page once and understands in under a minute what
TheoremMap is, what it found, and the argument of the proof.

Less text on the main page
1. ✅ Delete the "Words used here" glossary block; put each definition in a
   hover tooltip (?) on the term where it appears (results, red/amber,
   AI · tested, Lean-checked, blueprint, 95% interval).
2. ✅ "How this works, in four steps" becomes a one-line banner at the top
   ("New here? How TheoremMap works"), dismissible, remembered once closed.
3. ✅ The summary test table and the "What we compare" text move to the
   "How we check" tab. The main page keeps one line each: "Summaries:
   58/58 matched, 105/113 altered statements caught" and "Lean vs
   blueprint: 498 of 616 the same" with a link to the details.

Three layers on the Outline page
4. ✅ Hero strip: title and author, the three stat cards, the yellow
   headline finding (with its two texts side by side and the blueprint link).
5. ✅ The proof walkthrough directly under the hero, in its own card, with
   the search box at its top.
6. ✅ Two columns below: topics on the left (title and count only, click to
   expand), result cards on the right.

Bugs and loose ends
7. ✅ Topic descriptions: LaTeX written without `$` (`u \mapsto ...`,
   `e^(J(z))`) still shows raw. Re-name topics with the new `$...$` prompt,
   and widen the renderer's detection of bare LaTeX in prose.
8. ✅ "Group of 10", "Group of 5": these groups are declarations without
   summaries (off the main chain, mostly deleted by the prune). Name them
   from their Lean names without AI, or merge groups under 10 into "Other".
9. ❌ Map tab: confirm the topic/results levels and zoom work for a person.
10. ❌ One check in a real browser of every item above before calling it done.

11. ✅ "What we found": plain-English findings on each proof's page, from verified results (targets.json)

## Core mathematics roadmap

Direction (2026-12-11): TheoremMap becomes a meta-analysis of AI-written
formal proofs. RH is done first, to show the tools handle any proof; then
as many AI proofs as possible, each with a human-written baseline, and
analysis across all of them.

### 1. RH on the platform (neutral framing: what the code does, not "RH is proved")

- ✅ Original release (17M lines): whole-proof audit from the export
- ✅ Original release: top 5,000 by breadth-first order. Withdrawn as an
  account of the proof: breadth-first reaches wrappers and data bundles,
  not where the work is.
- 🔄 Original release, done properly: dominator tree of the whole export
  (1.27M project results, weighted by proof size) gives the spine; the 150
  results carrying at least 0.5% of the proof each, plus the 637
  definitions their statements use, are summarised bottom-up; walkthrough
  picks steps by weight; then compared with nasqret's independent account
- ❌ New definitions on the spine ("a hidden definition of the integers"),
  ranked by dominator weight, judged
- 🔄 The 76k-line rewrite `lsernau/grh-lean` (grh-compact, Lean 4.35):
  build here, then the full pipeline: extract, audit, compress, summaries,
  walkthrough, topics, evals, lean4checker, export
- ❌ Release vs rewrite: which results of the original survive, what
  replaced them; link out to nasqret.github.io/riemann-rev and the
  rewrite's README for the mathematics
- ⏹ Multi-day build of the release: stopped; not needed for the above

### 2. Corpus: as many AI-written proofs as possible, each with a human baseline

Inventory done (2026-12-11): about 60 public candidates, in batches, in
META.md. Read Lean Census (arXiv 2611.28430) first: it already compares AI
and human Lean code statistically.

Superseded candidate list:

Candidates (to check for public Lean source and buildable versions):
- AI: Seed-Prover (IMO 2025 ✅, Erdős ✅, imo_all, miniCTX-v2, PutnamBench),
  Delta-Prover, AlphaProof (IMO 2024), Aristotle (Harmonic, IMO 2025),
  Gauss (Strong PNT ✅, other Math Inc releases), DeepSeek-Prover /
  Kimina / Goedel-Prover outputs, the RH release and rewrite
- Human: PrimeNumberTheoremAnd ✅, Mathlib itself, FLT, Carleson, sphere
  packing, Compfiles (human IMO solutions, the direct match for AI IMO proofs)

### 3. Meta-analysis: what is different about proofs written by AI

Full plan and page design: META.md. Concept lens built (`theoremmap lens`,
concepts.json); first result on RH: "integers as a curve" carries 32% of
what riemannHypothesis uses, nearest 6 steps away.


Measured the same way on every project, AI against human, with intervals:
- compressibility per proof (whole rewrite, step deletion, pruning)
- duplication: the same statement proved more than once
- re-proving the library: lemmas whose statement already exists in Mathlib
- tactic profile: which tactics each writes (automation vs manual steps)
- shape of the dependency graph: islands and bridges, depth, how much is unused
- plan vs code: blueprint drift where a blueprint exists
- unusual routes: where an AI proof's decomposition differs from the human
  proof of the same theorem (IMO: AI vs Compfiles), and any AI-made general
  lemmas worth upstreaming

Open question to test, not assume: do AI proofs show any pattern that
suggests a different "understanding" of mathematics, rather than a
different style? Claims only where the measurement supports them.

### 4. Remaining items from before

Strong PNT is finished: 28,407 → 17,041 lines, every change through the
seven gates, project rebuilt, lean4checker passes in quick and
from-scratch modes. (The earlier RH plan, a multi-day build of the release
and compression of it, is replaced by section 1.)

4. ❌ IMO 2025: finish the last 4 targets, prune again, a same-basis token
   number to compare with ProofOptimizer's 49%, summaries
5. ❌ Stronger checks on summaries: back-translation (summary → Lean
   statement → proved equivalent), hypothesis claims (delete a hypothesis
   and recompile), regenerate failed summaries, hand-check more blueprint
   differences, a mathematician rates a sample
6. ❌ Stage 1 gaps: tactic count, compile time, non-standard imports

Your decisions: hosting, and sending an upstream pull request.
