# Meta-analysis: what changes when AI writes the proof?

Plan for the cross-project analysis and its page ("Across proofs" tab).
Every number on the page is computed the same way for every project, comes
with its sample size and interval, and links to the method. Claims are
stated as measurements; anything that would need a mathematician's
judgement is labelled as a pointer, not a finding.

## Questions

1. **Style.** Are AI-written proofs measurably different from human ones
   in length, redundancy, tactics and structure?
2. **Fidelity.** How often does AI-written code prove something other than
   its plan says (blueprint drift)?
3. **Reuse.** How often does AI re-prove what the library already has, and
   does it produce general lemmas worth adding to the library?
4. **Ideas.** Which mathematical ideas carry each proof (concept lenses),
   and are there routes in AI proofs that differ from the human proof of
   the same theorem? (The question behind "does AI see something we do
   not": answered only with evidence of different routes, never asserted.)

## Prior work (read; see learn/09-prior-work.md)

Lean Census already reports proof length, inline claims, tactic steps,
fan-in, instances and private declarations for AI against human libraries,
without controlling for subject and without matched pairs. TheoremMap's
own contributions are: measured redundancy (gated compression), matched
pairs of the same theorem, plan against code, what carries a proof
(dominators, concept lenses), and the reliability of AI explanations.

### Original notes

- **Lean Census** (arXiv 2611.28430, github.com/project-numina/lean-census):
  "a distributional analysis of AI-generated Lean code" against Mathlib and
  human corpora, with pinned AI and human corpora (`corpora.toml`). This
  overlaps question 1 (style). Read it before building the style metrics:
  reuse its corpora, do not repeat its measurements, and focus on what it
  does not do (gated compression, plan drift, matched pairs, concepts,
  summary reliability).
- **Pruned or Rewritten?** (arXiv 2611.38669): compares the three versions
  of the RH proof; only 0.18% of the rewrite's declarations match the
  original. Our RH release-vs-rewrite comparison would repeat it; cite it.

## Corpus (inventory of 2026-12-11; about 60 public candidates)

Verification below is each repo's own claim or a `sorry` grep; nothing is
built yet. Sizes are approximate.

**Batch 1: matched pairs, small, fast (start here)**
- IMO 2024: AlphaProof P1, P2, P6 (Lean 4.10; 138 / 88 / 207 lines) vs
  compfiles human solutions (Joseph Myers; 197 / 219 / 280 lines)
- IMO 2025: Seed-Prover (have it) and Harmonic Aristotle
  (harmonic-ai/IMO2025, Lean 4.20; P1 1,433, P3 433, P4 1,461, P5 728) vs
  compfiles human solutions (P1 1,381, P3 563, P4 687, P5 616). Three
  writers of the same four problems.
- Putnam 2025: Seed-Prover 1.5 (11/12), AxiomProver (12/12), Numina agent
  (12/12): AI against AI, no human Lean solutions exist
- Sphere packing in dimensions 8 and 24: Math Inc Gauss (180k lines,
  complete) vs the human project it started from (15k lines, incomplete)

**Batch 2: matched corpora (statistics, not single proofs)**
- miniCTX-v2 (Seed-Prover): about 545 AI proofs of lemmas whose human proofs
  exist upstream (FLT, Carleson, ConNF, HepLean, Mathlib): the best-matched
  large set
- plby/lean-proofs (Erdős problems): about 574 entries with a provenance
  label per entry (328 formal AI-only, 232 AI+human, 13 human-only)
- compfiles itself: about 236 files have an AI in their `Authors:` header,
  so AI and human solutions sit in one repo at one Lean version

**Batch 3: substantial AI developments (single projects)**
- Math Inc: RH for hyperelliptic curves (4k), Kakeya over finite fields
  (315), ZkLinalg (2k), FrontierMath hypergraphs (7.5k), Erdős 1196 (4k)
- Tao, Sendov's conjecture (30k, "essentially all Lean written by Claude
  Opus 5"); Tao, Heegner-Stark
- DeepMind AlphaProof Nexus results (45k lines; Erdős, OEIS, Stacks)
- Project Numina, Kakeya in dimension 3 (905 files)
- Axiom: Mordell, Weil, Dedekind zeta zero-free region; Stacks Project
  (in-repo split: `StacksCore` human-reviewed, `StacksFrontier` AI)

**Too big for this machine, or caveated**
- Anthropic FLT (about 1 GB of Lean; 5.5 h build at 96 jobs, about 153 GB
  RAM), Axiom CFSG (43M lines, about 24 h build): sample or skip
- DeepMind Formal Papers (about 18k papers): "megatheorems" are private
  axioms; audit per paper
- Conditional results (OpenAI PrimeGaps186, Axiom ERH totally real fields):
  analyse only as conditional
- Not public: AlphaProof beyond IMO 2024, Seed-Prover PutnamBench and 1.5
  IMO proofs, Aristotle Putnam, Goedel/BFS proof sets

## Metrics (one table row per project)

| Metric | How it is measured | Exists? |
|---|---|---|
| Compressibility | median per-proof cut from the AI rewrite, 40 longest proofs, failures as 0%, bootstrap interval | ✅ |
| Dead-step share | step deletion on the same proofs | ✅ |
| Duplication | share of theorems whose statement is proved more than once (exact printed statement) | ✅ |
| Unused share | declarations the main results do not need | ✅ |
| Re-proving the library | share of lemmas whose statement already exists in Mathlib (type match, then `exact?`) | ❌ |
| Tactic profile | share of automation (`simp`, `linarith`, `omega`, `aesop`, ...) vs manual steps per proof line | ❌ (Lean Census covers related statistics; compute only for comparison) |
| Shape | depth, share of links crossing topics (islands and bridges), fan-in of key lemmas | ✅ partly |
| Plan vs code | blueprint drift with its two controls, where a blueprint exists | ✅ Strong PNT |
| Concepts | share of the main result resting on each concept lens, with judged precision | ✅ RH |
| Summary reliability | statement matching with two judges and controls | ✅ |

New code needed: a `theoremmap meta` command that reads every project's
outputs and writes one table (out/meta.json); the Mathlib re-proving
check; the tactic profile (counted from source, no model).

## Page design ("Across proofs" tab)

1. **Headline.** One sentence and one chart: per-proof compressibility,
   AI projects against human ones, dots with intervals. Below it, 2-3 other
   headline numbers (duplication, drift) as small stat cards.
2. **The corpus.** A table: project, written by, size, verified how, and a
   small row of dots showing which analyses are done. Each row opens that
   project's page.
3. **Panels, one per question.** Each is one chart, one sentence saying
   what it shows, and a "how measured" link. Style (compressibility,
   duplication, dead steps, tactics); fidelity (drift); reuse
   (re-proving, candidate lemmas); shape (islands and bridges).
4. **Concept map.** A grid of concept (rows) by project (columns), each
   cell the share of the main result resting on that concept, with the
   judge's precision on hover. Shows which ideas carry which proofs.
5. **Pointers for a mathematician.** A short list of specific places where
   an AI proof takes a route the human proof does not, or builds a general
   lemma the library lacks, each linking to the code. Framed as questions.
6. **What we cannot say.** Sample sizes, judge caveats, name-based
   matching, and that no mathematician has reviewed the summaries yet.

## Order of work

1. Corpus inventory (running) and selection: buildable, sorry-free, with
   human counterparts where possible.
2. Bring each project through the pipeline (extract, audit, compress
   sample of 40, summaries, topics, lenses).
3. `theoremmap meta`, the two new measurements, then the page.
4. Pointers: compare AI and human proofs of the same IMO problems first;
   they are small enough to read side by side.
