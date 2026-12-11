import { useState } from "react";
import type { Bundle, Decl, Report, Topic } from "./types";
import { ProofView, TeX } from "./Details";

function headline(d: Decl): string {
  const t = d.summary?.intuition;
  if (!t) return d.id;
  // First sentence: a full stop followed by a capital letter or the end, so
  // "a_0 < a_1 < ..." and "e.g." do not end it.
  const m = t.match(/^.*?[^.][.!?](?=\s+[A-Z(]|\s*$)/);
  return (m ? m[0] : t).trim();
}

// Proof below a declaration, used to put the substantial steps first.
function weightOf(byId: Map<string, Decl>) {
  const memo = new Map<string, number>();
  const seen = (id: string): number => {
    if (memo.has(id)) return memo.get(id)!;
    memo.set(id, 0);
    const d = byId.get(id)!;
    const w = d.lines + d.deps.reduce((s, x) => s + (byId.has(x) ? seen(x) : 0), 0);
    memo.set(id, w);
    return w;
  };
  return seen;
}

function Card({
  id,
  byId,
  weight,
  open,
  toggle,
  showOnMap,
  depth,
  topics,
}: {
  id: string;
  byId: Map<string, Decl>;
  weight: (id: string) => number;
  open: Set<string>;
  toggle: (key: string) => void;
  showOnMap: (id: string) => void;
  depth: number;
  topics: Map<number, Topic>;
}) {
  const d = byId.get(id)!;
  const key = (part: string) => `${id}|${part}`;
  const kids = d.deps.filter((x) => byId.has(x)).sort((a, b) => weight(b) - weight(a));
  const main = kids.filter((x) => !byId.get(x)!.routine);
  const routine = kids.filter((x) => byId.get(x)!.routine);
  const s = d.summary;
  const expanded = open.has(key("kids"));
  return (
    <div className={"card " + d.status} id={`card-${id}`} style={{ marginLeft: depth ? 22 : 0 }}>
      <div className="card-head">
        <div className="card-title"><TeX text={headline(d)} /></div>
        <div className="card-badges">
          {d.summary && (
            <span
              className={"ck " + (d.checks_ok === false ? "warn" : "ai")}
              title={d.checks_ok === false
                ? "AI-written summary that failed a mechanical check (it names something the proof does not use)."
                : "AI-written summary. Not checked by Lean; tested by the evals (see the report card)."}
            >
              {d.checks_ok === false ? "AI · check failed" : "AI · tested"}
            </span>
          )}
          {d.compressed && <span className="ck lean" title="shorter proof accepted by all seven Lean checks">Lean-checked ✂</span>}
          {d.cluster != null && topics.get(d.cluster) && topics.get(d.cluster)!.title !== "Other" && (
            <span className="badge topic" title={topics.get(d.cluster)!.summary}>
              {topics.get(d.cluster)!.title}
            </span>
          )}
          {d.compressed && (
            <span className="badge" title="shorter proof, accepted by every Lean check">
              ✂ {d.compressed.old_lines}→{d.compressed.new_lines} lines
            </span>
          )}
          {!d.compressed && <span className="badge">{d.lines} lines</span>}
          {d.flags.map((f) => (
            <span key={f} className={"chip " + d.status}>
              {f.replace(/_/g, " ")}
            </span>
          ))}
        </div>
      </div>
      {s?.statement_latex && (
        <div className="card-stmt">
          <TeX text={s.statement_latex} math />
        </div>
      )}
      {!s && <pre className="card-lean">{d.type}</pre>}
      <div className="card-actions">
        {main.length + routine.length > 0 && (
          <button onClick={() => toggle(key("kids"))}>
            {expanded ? "▾" : "▸"} rests on {main.length} result{main.length === 1 ? "" : "s"}
            {routine.length > 0 && ` (+${routine.length} routine)`}
          </button>
        )}
        {s?.idea && <button onClick={() => toggle(key("idea"))}>proof idea</button>}
        <button onClick={() => toggle(key("lean"))}>{d.compressed ? "Lean proof ✂" : "Lean proof"}</button>
        <button onClick={() => showOnMap(id)}>show on map</button>
        <span className="card-name">{id}</span>
      </div>
      {open.has(key("idea")) && s?.idea && <p className="card-idea"><TeX text={s.idea} /></p>}
      {open.has(key("lean")) && (
        <>
          <pre className="card-lean">{d.type}</pre>
          <ProofView d={d} />
        </>
      )}
      {expanded && (
        <div className="card-kids">
          {main.map((x) => (
            <Card key={x} {...{ id: x, byId, weight, open, toggle, showOnMap, depth: depth + 1, topics }} />
          ))}
          {routine.length > 0 &&
            (open.has(key("routine")) ? (
              routine.map((x) => (
                <Card key={x} {...{ id: x, byId, weight, open, toggle, showOnMap, depth: depth + 1, topics }} />
              ))
            ) : (
              <button className="routine" onClick={() => toggle(key("routine"))}>
                + {routine.length} routine lemma{routine.length === 1 ? "" : "s"}
              </button>
            ))}
        </div>
      )}
    </div>
  );
}

// Short definitions shown on hover, instead of a glossary on the page.
export const DEFS: Record<string, string> = {
  results: "Named pieces of the proof: theorems, lemmas (smaller theorems used along the way) and definitions. Read directly from Lean, so exact.",
  red: "Something that weakens trust: a step left unproved (sorry), an extra assumption (axiom), code trusted without proof, or a statement that is trivially true.",
  amber: "Worth a look, not wrong: the same statement proved twice, or a proof of 50 lines or more.",
  lines: "Shorter proofs of the same statements, plus duplicates and unused results removed. Lean checked every change, then the whole project was rebuilt and re-checked independently.",
  summaries: "A plain-English explanation of each result, written by AI from the Lean code. Lean cannot check English, so the summaries are tested instead.",
  blueprint: "The plan of the proof in ordinary maths notation, like a paper. Each entry is tagged with the Lean result meant to formalise it. For Strong PNT, the project says humans provided it and the AI formalised from it; its public history is a single commit, so the timing cannot be checked.",
  judge: "A separate AI call used only for testing: it sees two texts and answers one yes/no question, and we know the right answer.",
  aitested: "Written by AI. Not checked by Lean; tested (see How we check).",
  leanchecked: "Shorter proof accepted only after Lean checked it proves exactly the same statement with no new assumptions.",
};

export function Tip({ k }: { k: keyof typeof DEFS }) {
  return (
    <span className="tip" tabIndex={0}>
      ?<span className="tip-text">{DEFS[k]}</span>
    </span>
  );
}

// Wilson 95% interval for k successes out of n, as percentages.
function wilson(k: number, n: number): [number, number] {
  if (!n) return [0, 100];
  const z = 1.96, p = k / n, d = 1 + (z * z) / n;
  const c = (p + (z * z) / (2 * n)) / d, h = (z * Math.sqrt((p * (1 - p)) / n + (z * z) / (4 * n * n))) / d;
  return [Math.round(100 * Math.max(0, c - h)), Math.round(100 * Math.min(1, c + h))];
}


const VERDICT: Record<string, string> = {
  same: "say the same thing",
  lean_stronger: "Lean proves more than the plan (fewer assumptions or a stronger conclusion)",
  lean_weaker: "Lean proves less than the plan (extra assumptions or a weaker conclusion)",
  different: "say different things",
  "not compared": "judge's answer could not be read",
};

// What the two documents are, and what is compared with what.
export function Compared({ r }: { r: Report }) {
  const d = r.drift ?? {};
  const total = Object.values(d).reduce((a, b) => a + b, 0);
  const decoy = r.drift_controls?.["control: other blueprint (should not be same)"];
  const planted = r.drift_controls?.["control: mutated Lean (should not be same)"];
  const notSame = (x?: Record<string, number>) => (x ? Object.entries(x).filter(([k]) => k !== "same").reduce((a, [, v]) => a + v, 0) : 0);
  const sum = (x?: Record<string, number>) => (x ? Object.values(x).reduce((a, b) => a + b, 0) : 0);
  return (
    <div className="compared">
      <h3>What we compare</h3>
      <p>This project comes with two descriptions of the same mathematics, written by different people for different readers:</p>
      <div className="compare2">
        <div className="docbox">
          <strong>The Lean code</strong>
          <p className="def">
            The formal proof, written mostly by an AI (Gauss). Lean has checked every step, so it is correct, but it is
            long and hard to read. From it we produce a plain-English <em>summary</em> of every result.
          </p>
        </div>
        <div className="docbox">
          <strong>The blueprint</strong>{" "}
          <a href={r.blueprint_url} target="_blank" rel="noreferrer">
            open it ↗
          </a>
          <p className="def">
            The plan of the proof in ordinary maths notation, like a paper, lemma by lemma. Each entry is tagged with
            the Lean result meant to formalise it ({r.blueprint_entries?.toLocaleString()} tagged here). The project
            says humans provided this blueprint and the AI formalised from it. Its public history is a single commit, so
            we cannot check what was written when.
          </p>
        </div>
      </div>
      <p>
        <strong>Lean statement vs blueprint statement.</strong> For each of the {total.toLocaleString()} tagged results,
        an AI judge reads the Lean statement and the blueprint's statement of the same result and says whether they
        claim the same thing. This finds places where the code proves something other than what the plan says.
      </p>
      <ul className="verdicts">
        {Object.entries(d)
          .sort((a, b) => b[1] - a[1])
          .map(([k, v]) => (
            <li key={k}>
              <strong>{v}</strong> {VERDICT[k] ?? k}
            </li>
          ))}
      </ul>
      {decoy && planted && (
        <p className="def">
          Controls: shown a Lean statement with the blueprint entry of a <em>different</em> result, the judge said "not the
          same" {notSame(decoy)} times out of {sum(decoy)}. Shown a Lean statement we had altered on purpose, it said
          "not the same" {notSame(planted)} out of {sum(planted)}, so about 1 real difference in {Math.round(sum(planted) / Math.max(1, sum(planted) - notSame(planted)))} goes
          unnoticed. Three of the flagged differences were checked by hand and were real.
        </p>
      )}
      <p className="def">
        Separately, our English summaries were checked against the blueprint as an answer key: for 15 sampled results,
        12 said the same thing as the blueprint and the other 3 turned out to be places where the Lean code itself
        differs from the plan.
      </p>
    </div>
  );
}

// The words this page uses, defined once. Shown on the report card and on
// the "How we check" page.
export function Glossary() {
  return (
    <details className="glossary">
      <summary>Words used here</summary>
      <dl>
        <dt>Lean</dt>
        <dd>A programming language for mathematics. A computer checks every step of a proof written in it.</dd>
        <dt>Result</dt>
        <dd>One named piece of the proof: a theorem, a lemma (a smaller theorem used along the way) or a definition.</dd>
        <dt>Statement</dt>
        <dd>
          What a result claims, exactly as written in Lean: its assumptions and its conclusion. For example{" "}
          <code>(t : ℝ) (ht : |t| &gt; 2) : … ≤ C · log(|t|+2)</code>.
        </dd>
        <dt>Proof</dt>
        <dd>The Lean code that shows the statement is true. Lean checks it.</dd>
        <dt>Blueprint</dt>
        <dd>
          The plan of the proof in ordinary maths notation, result by result, with each entry tagged with the Lean
          result meant to formalise it. For Strong PNT the project says humans provided it as input to the AI. Only
          some projects have one; Strong PNT's is at{" "}
          <a href="https://math-inc.github.io/strongpnt/blueprint/" target="_blank" rel="noreferrer">
            math-inc.github.io/strongpnt/blueprint
          </a>
          .
        </dd>
        <dt>Summary</dt>
        <dd>
          The plain-English explanation we generate for each result, written by an AI from the Lean statement and
          proof. Lean cannot check English, so summaries are tested instead.
        </dd>
        <dt>Judge</dt>
        <dd>
          A separate AI call used only for testing. It sees two texts and answers one yes/no question; it never sees
          the proof.
        </dd>
        <dt>Altered statement</dt>
        <dd>
          A copy of a real statement with one symbol changed on purpose, so that it says something different: for
          example <code>&lt;</code> turned into <code>≤</code>, or "for all" into "there exists".
        </dd>
        <dt>Control</dt>
        <dd>
          A run of a test where the right answer is known to be "no". If a test also says "yes" there, it is not
          measuring anything.
        </dd>
        <dt>Red / amber</dt>
        <dd>
          Red: something that weakens trust (a step left unproved, an extra assumption, a statement that is trivially
          true). Amber: worth a look (the same statement proved twice, or a proof of 50+ lines).
        </dd>
        <dt>Rewrite</dt>
        <dd>A shorter proof of the same statement. It is kept only if Lean checks it proves exactly the same thing.</dd>
        <dt>95% interval</dt>
        <dd>The range the true rate is likely in, given how many cases we tested. Fewer cases, wider range.</dd>
      </dl>
    </details>
  );
}

function Test({
  name,
  shown,
  question,
  right,
  value,
}: {
  name: string;
  shown: string;
  question: string;
  right: string;
  value?: string;
}) {
  if (!value) return null;
  const [k, n] = value.split("/").map(Number);
  if (!n) return null;
  const [lo, hi] = wilson(k, n);
  return (
    <tr>
      <td>
        <strong>{name}</strong>
      </td>
      <td>{shown}</td>
      <td>{question}</td>
      <td>{right}</td>
      <td className="num">
        <strong>{value}</strong>
        <div className="muted">
          {lo}–{hi}%
        </div>
      </td>
    </tr>
  );
}

// For the "How we check" tab: this proof's summary tests and blueprint comparison.
export function ProofChecks({ r }: { r: Report }) {
  const e = r.evals ?? {};
  return (
    <section>
      <h2>
        For this proof: <TeX text={r.title ?? ""} />
      </h2>
      {Object.keys(e).length > 0 && (
        <>
          <h3>How the summaries were tested</h3>
          <p className="def">
            Each test picks a random sample of results. A judge (a separate AI call) sees two texts and answers one
            yes/no question. We know the right answer in every case, so we can count how often the judge got it right.
          </p>
          <table className="tests">
            <thead>
              <tr>
                <th>Test</th>
                <th>The judge is shown</th>
                <th>and asked</th>
                <th>Right answer</th>
                <th>Got right (95% interval)</th>
              </tr>
            </thead>
            <tbody>
              <Test name="Real match" shown="a result's summary and its real Lean statement"
                question="Does this summary describe this statement?" right="yes" value={e["full: real accepted"]} />
              <Test name="Near miss" shown="the same summary and the statement with one symbol changed"
                question="Does this summary describe this statement?" right="no" value={e["full: mutants rejected"]} />
              <Test name="Control" shown="the statement and the summary of a different result"
                question="Does this summary describe this statement?" right="no" value={e["full: decoy rejected (control)"]} />
            </tbody>
          </table>
          <p className="def">
            <strong>Mechanical check</strong> (no AI): every lemma a summary says the proof uses must really be used, and
            every assumption it names must exist. Passed: <strong>{e["mechanical_pass"]}</strong>.
          </p>
        </>
      )}
      {r.blueprint_url && <Compared r={r} />}
    </section>
  );
}

// First screen: what this proof is, three numbers, one finding.
function ReportCard({ r, byId, onChecks }: { r: Report; byId: Map<string, Decl>; onChecks: () => void }) {
  const [a, b] = r.project_lines ?? r.proof_lines;
  const cut = a ? Math.round((100 * (a - b)) / a) : 0;
  const e = r.evals ?? {};
  const sd = r.surprise_decl ? byId.get(r.surprise_decl) : undefined;
  const same = r.drift?.same;
  const compared = r.drift ? Object.values(r.drift).reduce((x, y) => x + y, 0) : 0;
  return (
    <section className="report">
      <div className="report-title">
        <TeX text={r.title ?? ""} />
      </div>
      <div className="muted">
        by {r.by}
        {r.written_by && ` · written by ${r.written_by}`}
      </div>
      <div className="report-numbers">
        <div className="stat">
          <div className="big">{r.results.toLocaleString()}</div>
          results <Tip k="results" />
          <div>
            <span style={{ color: "#d64545" }}>{r.red} red</span> <Tip k="red" /> ·{" "}
            <span style={{ color: "#b07a0a" }}>{r.amber} amber</span> <Tip k="amber" />
          </div>
        </div>
        <div className="stat">
          <div className="big">{a ? `−${cut}%` : "–"}</div>
          {a ? `${a.toLocaleString()} → ${b.toLocaleString()} lines` : "not compressed yet"} <Tip k="lines" />
          <div>
            <span className="ck lean">Lean-checked</span>
          </div>
        </div>
        <div className="stat">
          <div className="big">{r.summarised.toLocaleString()}</div>
          plain-English summaries <Tip k="summaries" />
          <div>
            <span className="ck ai">AI · tested</span>
          </div>
        </div>
      </div>
      {r.surprise && (
        <div className="surprise">
          <p>
            <strong>Finding:</strong> <TeX text={r.surprise} />
          </p>
          {sd?.blueprint?.statement && (
            <div className="compare2">
              <div>
                <div className="muted">
                  Blueprint <Tip k="blueprint" />
                  {sd.blueprint.url && (
                    <>
                      {" · "}
                      <a href={sd.blueprint.url} target="_blank" rel="noreferrer">open ↗</a>
                    </>
                  )}
                </div>
                <div className="bp">
                  <TeX text={sd.blueprint.statement} />
                </div>
              </div>
              <div>
                <div className="muted">
                  Lean: <code>{sd.id}</code>
                </div>
                <pre>{sd.type}</pre>
              </div>
            </div>
          )}
        </div>
      )}
      <div className="trust">
        {e["full: real accepted"] && (
          <span>
            Summaries: <strong>{e["full: real accepted"]}</strong> matched their statement,{" "}
            <strong>{e["full: mutants rejected"]}</strong> near misses caught
          </span>
        )}
        {compared > 0 && (
          <span>
            Lean vs blueprint <Tip k="blueprint" />: <strong>{same}</strong> of {compared} say the same thing
          </span>
        )}
        <a onClick={onChecks}>how we check →</a>
      </div>
      {r.lenses && r.lenses.length > 0 && (
        <div className="lenses">
          {r.lenses.map((l) => (
            <div key={l.key} className="def">
              <strong>Concept: {l.concept}.</strong> {l.count.toLocaleString()} results
              {l.nearest_to_main != null && `, the nearest ${l.nearest_to_main} steps from the main result`};{" "}
              {Math.round(100 * l.share_of_main_resting_on_it)}% of what the main result uses rests on them. A judge found{" "}
              {l.precision.yes}/{l.precision.n} of a sample use the idea directly (the rest are supporting lemmas around it).
              Highlight them on the Map tab.
            </div>
          ))}
        </div>
      )}
      {r.export && (
        <div className="export">
          <a className="download" href={"/" + r.export.zip} download>
            ⬇ Download the compressed proof (.zip, {Math.round(r.export.bytes / 1024)} KB)
          </a>
          <span className="def">
            {r.export.note} {r.export.files.length} Lean file{r.export.files.length === 1 ? "" : "s"}, laid out like the
            original project, with diffs and a README.
          </span>
        </div>
      )}
    </section>
  );
}

// "What we found": a few plain-English findings per proof, from verified results.
function Findings({ r, reveal }: { r: Report; reveal: (id: string) => void }) {
  if (!r.findings?.length) return null;
  return (
    <section className="findings">
      <h2>What we found</h2>
      <div className="finding-grid">
        {r.findings.map((f) => (
          <div className="finding" key={f.title}>
            <h3>
              <TeX text={f.title} />
            </h3>
            <p>
              <TeX text={f.text} />
            </p>
            {f.decl && (
              <a onClick={() => reveal(f.decl!)} className="def">
                see <code>{f.decl}</code> →
              </a>
            )}
          </div>
        ))}
      </div>
    </section>
  );
}

// One line for newcomers; the four steps open on click; closing it is remembered.
function Intro({ bundle }: { bundle: Bundle }) {
  const [hidden, setHidden] = useState(() => localStorage.getItem("introClosed") === "1");
  const [open, setOpen] = useState(false);
  if (hidden) return null;
  const n = bundle.nodes.length;
  const flagged = bundle.nodes.filter((d) => d.status !== "green").length;
  const red = bundle.nodes.filter((d) => d.status === "red").length;
  const comp = bundle.nodes.filter((d) => d.compressed);
  const before = comp.reduce((a, d) => a + d.compressed!.old_lines, 0);
  const after = comp.reduce((a, d) => a + d.compressed!.new_lines, 0);
  const summarised = bundle.nodes.filter((d) => d.summary).length;
  return (
    <div className="intro-banner">
      <span>
        <strong>New here?</strong> TheoremMap takes a huge computer-checked proof, finds problems, shortens it and
        explains it in English.{" "}
        <a onClick={() => setOpen(!open)}>{open ? "hide the 4 steps" : "how it works (4 steps)"}</a>
      </span>
      <button className="close" title="don't show again" onClick={() => { localStorage.setItem("introClosed", "1"); setHidden(true); }}>
        ×
      </button>
      {open && (
      <dl>
          <dt>1. Take it apart</dt>
          <dd>
            The proof is made of {n.toLocaleString()} named results (theorems, lemmas, definitions), each using others.
            We read exactly which uses which from Lean itself, so this part involves no guessing.
          </dd>
          <dt>2. Check for problems</dt>
          <dd>
            Each result is checked for things that would weaken trust: a step left unproved (<code>sorry</code>), an
            extra assumption (axiom), a shortcut that trusts compiled code, or a statement that is trivially true.{" "}
            {red ? `${red} results have such a problem (red).` : "None has such a problem."} {flagged - red} more are
            worth a look (amber): the same statement proved twice, or a proof of 50 lines or more.
          </dd>
          <dt>3. Shorten the proofs</dt>
          <dd>
            {comp.length
              ? `An AI rewrote ${comp.length} long proofs; together they went from ${before.toLocaleString()} to ${after.toLocaleString()} lines. `
              : "No proofs have been shortened yet. "}
            A rewrite is kept only if Lean checks that it proves exactly the same statement with no new assumptions.
            Open a result marked ✂ and press "Compressed" to see what was cut.
          </dd>
          <dt>4. Explain in English</dt>
          <dd>
            {summarised.toLocaleString()} results have a plain-English summary, written by AI starting from the simplest
            results and working up, so each summary can lean on the ones below it. Lean cannot check English, so the
            summaries are tested instead: for example, a judge must tell a result's real statement from a slightly
            altered one using only the summary. Treat them as a guide, not as proof.
          </dd>
        </dl>
      )}
    </div>
  );
}

export default function Outline({
  bundle,
  byId,
  showOnMap,
  onChecks,
}: {
  bundle: Bundle;
  byId: Map<string, Decl>;
  showOnMap: (id: string) => void;
  onChecks: () => void;
}) {
  const [open, setOpen] = useState<Set<string>>(new Set([`${bundle.root}|kids`]));
  const [q, setQ] = useState("");
  const toggle = (k: string) =>
    setOpen((o) => {
      const n = new Set(o);
      n.has(k) ? n.delete(k) : n.add(k);
      return n;
    });
  const weight = weightOf(byId);
  const story = bundle.story;
  const topics = new Map((bundle.clusters ?? []).map((t) => [t.id, t]));
  const members = (t: number) =>
    bundle.nodes.filter((d) => d.cluster === t).sort((a, b) => b.blast - a.blast);

  // Open every card on a path from the main result down to `target`.
  function reveal(target: string) {
    const parent = new Map<string, string>();
    const queue = [bundle.root];
    while (queue.length && !parent.has(target)) {
      const u = queue.shift()!;
      for (const v of byId.get(u)!.deps)
        if (byId.has(v) && !parent.has(v) && v !== bundle.root) {
          parent.set(v, u);
          queue.push(v);
        }
    }
    if (target !== bundle.root && !parent.has(target)) {
      showOnMap(target); // not under the main result: show it on the map instead
      return;
    }
    setOpen((o) => {
      const n = new Set(o);
      for (let v = target; parent.has(v); v = parent.get(v)!) {
        const p = parent.get(v)!;
        n.add(`${p}|kids`);
        if (byId.get(v)!.routine) n.add(`${p}|routine`);
      }
      return n;
    });
    setTimeout(() => document.getElementById(`card-${target}`)?.scrollIntoView({ behavior: "smooth", block: "center" }), 50);
  }
  // Plain-English search: rank declarations by how many query words appear
  // in their name, summary or statement.
  const hits = (() => {
    const words = q.toLowerCase().split(/\s+/).filter((w) => w.length > 1);
    if (!words.length) return [];
    const scored = bundle.nodes.map((d) => {
      const s = d.summary;
      const hay = `${d.id} ${s?.intuition ?? ""} ${s?.idea ?? ""} ${s?.statement_latex ?? ""}`.toLowerCase();
      return { d, score: words.filter((w) => hay.includes(w)).length };
    });
    return scored
      .filter((x) => x.score > 0)
      .sort((a, b) => b.score - a.score || b.d.blast - a.d.blast)
      .slice(0, 15);
  })();

  const searchBox = (
    <>
      <input
        className="search"
        placeholder="search the proof in plain English, e.g. zero-free region, Euler product"
        value={q}
        onChange={(e) => setQ(e.target.value)}
      />
      {hits.length > 0 && (
        <ul className="hits">
          {hits.map(({ d }) => (
            <li key={d.id}>
              <a onClick={() => { setQ(""); reveal(d.id); }}><TeX text={headline(d)} /></a>{" "}
              <span className="card-name">{d.id}</span>
            </li>
          ))}
        </ul>
      )}
    </>
  );
  const named = (bundle.clusters ?? []).filter((t) => t.title !== "Other" && !/^Group of \d+$/.test(t.title));
  return (
    <div className="outline wide">
      <Intro bundle={bundle} />
      {bundle.report && <ReportCard r={bundle.report} byId={byId} onChecks={onChecks} />}
      {bundle.report && <Findings r={bundle.report} reveal={reveal} />}

      <section className="story">
        {searchBox}
        {story?.steps?.length ? (
          <>
            <h2><TeX text={story.title ?? "How the proof works"} /></h2>
            {story.overview && (
              <p>
                <TeX text={story.overview} />
              </p>
            )}
            <ol>
              {story.steps.map((st, i) => (
                <li key={i}>
                  <TeX text={st.text} />{" "}
                  {st.names.map((n) => (
                    <a key={n} className="step-ref" onClick={() => reveal(n)} title="open this result below">
                      {n}
                    </a>
                  ))}
                </li>
              ))}
            </ol>
            <p className="muted">Written by AI from the results it cites; each name opens that result below.</p>
          </>
        ) : (
          <p className="muted">No walkthrough for this proof yet.</p>
        )}
      </section>

      <div className="explorer">
        {named.length > 0 && (
          <aside className="topics">
            <h3>Topics</h3>
            {named.map((t) => (
              <div key={t.id} className="topic-row">
                <a onClick={() => toggle(`topic|${t.id}`)}>
                  <TeX text={t.title} /> <span className="muted">{t.size}</span>
                </a>
                {open.has(`topic|${t.id}`) && (
                  <div className="topic-open">
                    <p className="def"><TeX text={t.summary} /></p>
                    {members(t.id).slice(0, 8).map((d) => (
                      <div key={d.id}>
                        <a onClick={() => reveal(d.id)} className="topic-member"><TeX text={headline(d)} /></a>
                      </div>
                    ))}
                  </div>
                )}
              </div>
            ))}
          </aside>
        )}
        <div className="cards">
          <h3>The main result and what it rests on</h3>
          <Card {...{ id: bundle.root, byId, weight, open, toggle, showOnMap, depth: 0, topics }} />
        </div>
      </div>
    </div>
  );
}
