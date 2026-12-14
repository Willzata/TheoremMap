import { useEffect, useState } from "react";

type Row = {
  stem: string;
  label: string;
  written_by: string;
  declarations: number;
  theorems: number;
  duplicate_share: number;
  compress?: { n: number; accepted: number; median_cut: number; interval: [number, number]; median_length: number } | null;
  project_lines?: [number, number];
  evals?: Record<string, string>;
};
type Pair = { problem: string; writer: string; tokens?: number; missing?: boolean; axioms?: string[] };
type Tactics = { per_1k: Record<string, number>; automation_share: number };
type MiniCtx = {
  n: number;
  median_ratio: number;
  ai_shorter: number;
  with_search_left: number;
  per_project: Record<string, { n: number; median_ratio: number; ai_shorter: number }>;
};
type MetaData = {
  projects: Row[];
  pairs: Record<string, Pair[]>;
  tactics?: Record<string, Record<string, Tactics>>;
  minictx?: MiniCtx;
};

function TacticTable({ data, title }: { data: Record<string, Tactics>; title: string }) {
  return (
    <div className="pairtable">
      <h3>{title}</h3>
      <table className="tests">
        <thead>
          <tr>
            <th>Writer</th>
            <th>Automation</th>
            <th>Most used (per 1,000 tokens)</th>
          </tr>
        </thead>
        <tbody>
          {Object.entries(data).map(([w, t]) => (
            <tr key={w}>
              <td style={{ color: colour(w) }}>{w}</td>
              <td className="num">{Math.round(100 * t.automation_share)}%</td>
              <td>
                {Object.entries(t.per_1k)
                  .sort((a, b) => b[1] - a[1])
                  .slice(0, 4)
                  .map(([k, v]) => `${k} ${v.toFixed(1)}`)
                  .join(", ")}
              </td>
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}

const AI = "#d0681e";
const HUMAN = "#1a5fb4";
const colour = (w: string) => (w === "people" || w.startsWith("human") ? HUMAN : AI);

// Dots with interval bars, one row per project.
function DotPlot({ rows }: { rows: Row[] }) {
  const rs = rows.filter((r) => r.compress && r.compress.n >= 10);
  const W = 640, rowH = 34, left = 230, right = 30;
  const x = (v: number) => left + v * (W - left - right);
  return (
    <svg width={W} height={rs.length * rowH + 40} className="chart">
      {[0, 0.25, 0.5, 0.75, 1].map((t) => (
        <g key={t}>
          <line x1={x(t)} x2={x(t)} y1={10} y2={rs.length * rowH + 14} stroke="#eee" />
          <text x={x(t)} y={rs.length * rowH + 30} fontSize={11} textAnchor="middle" fill="#666">
            {Math.round(t * 100)}%
          </text>
        </g>
      ))}
      {rs.map((r, i) => {
        const y = 24 + i * rowH, c = r.compress!;
        return (
          <g key={r.stem}>
            <text x={left - 10} y={y + 4} fontSize={12} textAnchor="end">
              {r.label}
            </text>
            <line x1={x(c.interval[0])} x2={x(c.interval[1])} y1={y} y2={y} stroke={colour(r.written_by)} strokeWidth={3} opacity={0.4} />
            <circle cx={x(c.median_cut)} cy={y} r={6} fill={colour(r.written_by)} />
            <text x={x(c.median_cut) + 10} y={y - 8} fontSize={11} fill="#333">
              {Math.round(c.median_cut * 100)}%
            </text>
          </g>
        );
      })}
    </svg>
  );
}

function PairTable({ rows, title }: { rows: Pair[]; title: string }) {
  const problems = [...new Set(rows.map((r) => r.problem))];
  const writers = [...new Set(rows.map((r) => r.writer))];
  return (
    <div className="pairtable">
      <h3>{title}</h3>
      <table className="tests">
        <thead>
          <tr>
            <th>Problem</th>
            {writers.map((w) => (
              <th key={w} style={{ color: colour(w) }}>
                {w}
              </th>
            ))}
          </tr>
        </thead>
        <tbody>
          {problems.map((p) => {
            const cells = writers.map((w) => rows.find((r) => r.problem === p && r.writer === w));
            const vals = cells.map((c) => (c && !c.missing ? c.tokens ?? Infinity : Infinity));
            const best = Math.min(...vals);
            return (
              <tr key={p}>
                <td>{p}</td>
                {cells.map((c, i) => (
                  <td key={i} className="num" style={{ fontWeight: vals[i] === best ? 700 : 400 }}>
                    {!c || c.missing ? "–" : c.tokens?.toLocaleString()}
                    {c?.axioms?.includes("Lean.ofReduceBool") && <sup title="uses native_decide">†</sup>}
                  </td>
                ))}
              </tr>
            );
          })}
        </tbody>
      </table>
      <p className="def">
        Tokens of Lean code (comments and layout ignored). Bold: the shortest proof of that problem.
        {rows.some((r) => r.axioms?.includes("Lean.ofReduceBool")) &&
          " †: the proof uses native_decide, so it trusts Lean's compiler as well as its kernel."}
      </p>
    </div>
  );
}

export default function Meta() {
  const [d, setD] = useState<MetaData | null>(null);
  useEffect(() => {
    fetch("/meta.json").then((r) => r.json()).then(setD);
  }, []);
  if (!d) return <div className="outline">Loading…</div>;
  return (
    <div className="outline wide meta">
      <h2>Across proofs: what changes when AI writes the proof?</h2>
      <p>
        Every project on this site, measured the same way. <span style={{ color: AI }}>■ written by AI</span>{" "}
        <span style={{ color: HUMAN }}>■ written by people</span>
      </p>

      <section className="panel">
        <h3>How much of each proof can be cut</h3>
        <p className="def">
          The same AI rewriter, run on each project's 40 longest proofs; a rewrite counts only if Lean checks it proves
          the same statement with no new assumptions. Dot: median share of lines cut per proof (failed rewrites count
          as 0%). Bar: 95% interval.
        </p>
        <DotPlot rows={d.projects} />
        <p>
          It depends on the system, not just on whether AI wrote it: Seed-Prover's and Gauss's proofs lose two thirds
          or more of their length, while Aristotle's, on the same IMO problems as Seed-Prover's, lose little more than
          the human-written project's.
        </p>
      </section>

      <section className="panel">
        <h3>The same problem, different writers</h3>
        <p className="def">
          Comparing whole libraries mixes up who wrote a proof with what it is about. These are the same problems,
          proved by different AI systems and by people.
        </p>
        <div className="pairgrid">
          {d.pairs["imo2025"] && (
            <PairTable
              rows={d.pairs["imo2025"].map((r) => ({ ...r, problem: r.problem.replace("IMO 2025 ", "") }))}
              title="IMO 2025"
            />
          )}
          {d.pairs["putnam2025"] && <PairTable rows={d.pairs["putnam2025"]} title="Putnam 2025 (no human Lean solutions exist)" />}
        </div>
        <p>
          On IMO 2025 the human proof is the shortest of all four problems; among AI systems the gap between writers
          on one problem can be six-fold.
        </p>
      </section>

      {d.minictx && (
        <section className="panel">
          <h3>Research-level theorems: Seed-Prover against the original authors</h3>
          <p className="def">
            miniCTX-v2 takes theorems from seven real Lean projects, each with its human proof. Seed-Prover published
            proofs of {d.minictx.n}. Ratio: Seed-Prover's tokens (helper lemmas included) over the human proof's
            tokens, same counter.
          </p>
          <table className="tests">
            <thead>
              <tr>
                <th>Project</th>
                <th>Theorems</th>
                <th>Median ratio</th>
                <th>AI shorter</th>
              </tr>
            </thead>
            <tbody>
              {Object.entries(d.minictx.per_project).map(([p, v]) => (
                <tr key={p}>
                  <td>{p}</td>
                  <td className="num">{v.n}</td>
                  <td className="num">{v.median_ratio.toFixed(1)}×</td>
                  <td className="num">{v.ai_shorter}</td>
                </tr>
              ))}
            </tbody>
          </table>
          <p>
            Seed-Prover's proof is a median {d.minictx.median_ratio.toFixed(0)} times the human one and shorter in{" "}
            {d.minictx.ai_shorter} of {d.minictx.n}. Many human proofs are one step (a quarter are five tokens or
            fewer, often <code>rfl</code>); where the human proof has 50 tokens or more the ratio is still 5.5×.{" "}
            {d.minictx.with_search_left} of Seed-Prover's proofs still contain a search command such as{" "}
            <code>exact?</code>, which Lean accepts but which a person would replace with the lemma it finds. These are
            the files as published; we have not re-checked them in Lean.
          </p>
        </section>
      )}

      {d.tactics?.imo2025 && (
        <section className="panel">
          <h3>Which tactics</h3>
          <p className="def">
            Automation: share of tactic uses that are search procedures (simp, omega, linarith, nlinarith, norm_num,
            aesop, decide, grind and similar) rather than single steps (rw, exact, apply, intro). Same problems as above.
          </p>
          <div className="pairgrid">
            <TacticTable data={d.tactics.imo2025} title="IMO 2025" />
            {d.tactics.putnam2025 && <TacticTable data={d.tactics.putnam2025} title="Putnam 2025 (11 problems)" />}
          </div>
          <p>
            On IMO 2025 both AI systems lean on automation more than the human writers (51% and 56% against 33%);
            Aristotle uses aesop and decide most. On Putnam 2025 the three AI systems sit at 33–40%, close to the human
            IMO figure, so automation share is not a reliable sign of an AI writer. The human files use a newer Lean
            with grind, which the AI systems' versions lack.
          </p>
        </section>
      )}

      <section className="panel">
        <h3>Repeating itself</h3>
        <p className="def">Share of theorems whose exact statement is proved more than once in the same project.</p>
        <table className="tests">
          <tbody>
            {d.projects.map((r) => (
              <tr key={r.stem}>
                <td style={{ color: colour(r.written_by) }}>{r.label}</td>
                <td className="num">{(100 * r.duplicate_share).toFixed(1)}%</td>
                <td>
                  <span className="hbar" style={{ width: `${Math.min(300, 800 * r.duplicate_share)}px`, background: colour(r.written_by) }} />
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </section>

      <section className="panel">
        <h3>Can the AI explanations be trusted?</h3>
        <p className="def">
          Every page explains each result in plain English, written by an AI. These are our checks on those
          explanations. Mechanical: every lemma and hypothesis an explanation names really exists and is used. Real
          accepted: a second AI (the judge), shown a sample of explanations with their Lean statements, agrees they
          match. Altered rejected: the judge spots when the statement has been subtly changed (a flipped inequality,
          a dropped hypothesis).
        </p>
        <table className="tests">
          <thead>
            <tr>
              <th>Project</th>
              <th>Mechanical</th>
              <th>Real accepted</th>
              <th>Altered rejected</th>
            </tr>
          </thead>
          <tbody>
            {d.projects
              .filter((r) => r.evals)
              .map((r) => (
                <tr key={r.stem}>
                  <td style={{ color: colour(r.written_by) }}>{r.label}</td>
                  <td className="num">{r.evals!["mechanical_pass"]}</td>
                  <td className="num">{r.evals!["full: real accepted"]}</td>
                  <td className="num">{r.evals!["full: mutants rejected"]}</td>
                </tr>
              ))}
          </tbody>
        </table>
      </section>

      <section className="panel">
        <h3>What this does not show</h3>
        <ul className="def">
          <li>One human-written project and a handful of matched problems: small samples.</li>
          <li>Length is not readability, and a shorter proof is not always a better one.</li>
          <li>
            Human competition solutions were polished afterwards; AI ones were written fast. Whole-library style
            statistics are covered by Lean Census (arXiv 2611.28430).
          </li>
        </ul>
      </section>
    </div>
  );
}
