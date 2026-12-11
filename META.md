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

## Corpus

See the "Corpus" section of ROADMAP.md (filled from the inventory). Each
project records: who wrote it (AI system or people), size, Lean/Mathlib
version, how it was verified, and whether a human proof of the same
statements exists. Pairs (AI and human proof of the same theorem, e.g.
IMO problems vs Compfiles) are the strongest comparisons.

## Metrics (one table row per project)

| Metric | How it is measured | Exists? |
|---|---|---|
| Compressibility | median per-proof cut from the AI rewrite, 40 longest proofs, failures as 0%, bootstrap interval | ✅ |
| Dead-step share | step deletion on the same proofs | ✅ |
| Duplication | share of theorems whose statement is proved more than once (exact printed statement) | ✅ |
| Unused share | declarations the main results do not need | ✅ |
| Re-proving the library | share of lemmas whose statement already exists in Mathlib (type match, then `exact?`) | ❌ |
| Tactic profile | share of automation (`simp`, `linarith`, `omega`, `aesop`, ...) vs manual steps per proof line | ❌ |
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
