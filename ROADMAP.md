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
- ⚠️ Gate checker on Lean 4.36 (PrimeNumberTheoremAnd): Compare.lean does
  not compile there, and the text scan rejects `set_option` that the
  original proofs already use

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
- ❌ "Export a GitHub pull request" button for compressed proofs
- ❌ "Ask this lemma": chat limited to the declaration and its dependencies

## Targets

| Proof | Map | Compressed | Summarised |
|---|---|---|---|
| Erdős #1051 (Seed-Prover) | ✅ | ✅ 978 → 224 lines in rewritten proofs | ✅ |
| Strong PNT (Math Inc) | ✅ | ✅ 28,407 → 17,041 lines (−40%), lean4checker passes | ✅ |
| IMO 2025 (Seed-Prover) | ✅ | 🔄 97 of 103 accepted, 7,395 → 1,234 lines | ❌ |
| PrimeNumberTheoremAnd (human) | ✅ | ✅ sample of 40: median cut 18% | ❌ |
| Riemann Hypothesis (Alpöge) | ✅ whole proof, audit | ❌ cannot build locally | 🔄 top 5,000 of ~800k |

## From the external review (2026-12-10)

- ❌ Same-basis IMO number (whole files, comparable with ProofOptimizer's 49%)
- ✅ Human baseline: 40 longest PrimeNumberTheoremAnd proofs, median cut 18% vs 65–83% for AI proofs (learn/08)
- ❌ Report card per proof as the first screen; check badge on every claim
  (Lean-checked / eval-passed with rate / unchecked)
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

## Next, in order

0. Review items above, in this order: same-basis IMO number, human
   baseline, report card and badges, intervals and second judge,
   step-by-step compression
1. A person checks the viewer (everything marked †)
2. Fix the Lean 4.36 gates; run the human vs AI compression comparison
3. Finish IMO 2025: whole-file check, prune again, summaries
4. Viewer: tabs, "Ask this lemma", filter toggles, `have`-step zoom, PR export
5. Cheaper summaries, then further into RH
6. Stage 1 gaps: tactic count, compile time, import flags
7. Evals and checks the README promises: back-translation, hypothesis
   claims, regenerating failed summaries, an independent checker
