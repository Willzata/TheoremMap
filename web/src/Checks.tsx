import { useEffect, useState } from "react";
import { TeX } from "./tex";
import { ProofCompare } from "./Details";
import { Glossary, ProofChecks } from "./Outline";
import type { Bundle } from "./types";

type Gate = { id: string; title: string; plain: string };
type Planted = { what: string; code: string; caught_by: string[] };
type ChecksData = {
  gates: Gate[];
  planted: Planted[];
  real: {
    accepted?: { project: string; decl: string; old_lines: number; new_lines: number; proof: string; source?: string };
    compiles?: { project: string; decl: string; proof: string; error: string; source?: string };
    no_new_decls?: { project: string; decl: string; proof: string; source?: string };
  };
  match: { decl: string; summary: string; real: string; altered: string[] } | null;
  counterfeit: { decl: string; statement: string; intuition: string } | null;
};


export default function Checks({ bundle }: { bundle: Bundle | null }) {
  const [d, setD] = useState<ChecksData | null>(null);
  useEffect(() => {
    fetch("/checks.json").then((r) => r.json()).then(setD);
  }, []);
  if (!d) return <div className="outline">Loading…</div>;
  const title = (id: string) => d.gates.find((g) => g.id === id)?.title ?? id;
  const r = d.real;
  return (
    <div className="outline checks">
      <h2>How we check our work</h2>
      <p>
        TheoremMap changes proofs (to make them shorter) and describes them in English. Both can go wrong: an AI can
        produce a "proof" that cheats, and a summary can say something the proof does not. This page shows every check
        we run, with real examples.
      </p>

      {bundle?.report && <ProofChecks r={bundle.report} />}

      <h2>1. Checking a shortened proof</h2>
      <p>
        An AI proposes a shorter proof of one result. It is kept only if it passes all seven checks below. If any
        check fails, the original proof stays. Lean, not the AI, decides.
      </p>
      <ol className="gates">
        {d.gates.map((g) => (
          <li key={g.id}>
            <strong>{g.title}.</strong> <TeX text={g.plain} />
          </li>
        ))}
      </ol>

      {r.accepted && (
        <section className="example ok">
          <h3>A real accepted rewrite</h3>
          <p>
            <code>{r.accepted.decl}</code> from <code>{r.accepted.project}</code>: {r.accepted.old_lines} lines became{" "}
            {r.accepted.new_lines}, and the new proof passed all seven checks. Switch between the two versions:
          </p>
          {r.accepted.source ? (
            <ProofCompare
              source={r.accepted.source}
              proof={r.accepted.proof}
              before={`${r.accepted.decl} (${r.accepted.project})`}
              after={`${r.accepted.decl}_compressed (${r.accepted.project}_compressed)`}
            />
          ) : (
            <pre>{r.accepted.proof}</pre>
          )}
        </section>
      )}
      {r.compiles && (
        <section className="example bad">
          <h3>A real rejected rewrite: it did not work</h3>
          <p>
            <code>{r.compiles.decl}</code> from <code>{r.compiles.project}</code>. The AI's shorter proof left a step
            unproved, so Lean rejected it and the original stays. The attempted rewrite:
          </p>
          {r.compiles.source && (
            <ProofCompare
              source={r.compiles.source}
              proof={r.compiles.proof}
              before={`${r.compiles.decl} (${r.compiles.project})`}
              after={`${r.compiles.decl}_attempted (rejected)`}
            />
          )}
          <p>Lean's message, which goes back to the AI for its next attempt:</p>
          <pre>{r.compiles.error}</pre>
        </section>
      )}
      {r.no_new_decls && (
        <section className="example bad">
          <h3>A real rejected rewrite: it moved the work elsewhere</h3>
          <p>
            <code>{r.no_new_decls.decl}</code> from <code>{r.no_new_decls.project}</code>. The rewrite compiled, but
            only because the AI added new helper declarations next to it, which is not allowed. The attempted rewrite:
          </p>
          {r.no_new_decls.source && (
            <ProofCompare
              source={r.no_new_decls.source}
              proof={r.no_new_decls.proof}
              before={`${r.no_new_decls.decl} (${r.no_new_decls.project})`}
              after={`${r.no_new_decls.decl}_attempted (rejected)`}
            />
          )}
        </section>
      )}

      <h3>Cheats we planted to test the checks</h3>
      <p>
        To know the checks work, we wrote rewrites that cheat on purpose. Each is part of the automatic test suite and
        must be caught by exactly the checks listed.
      </p>
      {d.planted.map((p) => (
        <div className="example bad" key={p.what}>
          <strong>{p.what}</strong>
          <pre>{p.code}</pre>
          <span className="muted">caught by: {p.caught_by.map(title).join("; ")}</span>
        </div>
      ))}

      <h2>2. Deleting declarations nothing uses</h2>
      <p>
        After shortening, some helper lemmas are no longer needed by the main result. We delete them, then rebuild the
        whole project from scratch and check the main result still has the same statement and assumptions. That final
        rebuild has caught three of our own mistakes, before anything was accepted:
      </p>
      <ul>
        <li>
          Two lemmas with the same statement were merged, but one took its inputs explicitly and the other implicitly,
          so code written for one broke with the other.
        </li>
        <li>
          A lemma was named inside a <code>simp [...]</code> list but never actually used by the finished proof, so it
          looked unused; deleting it broke the build.
        </li>
        <li>
          A line defining the notation <TeX text="$\zeta$" /> for the zeta function looked like an unused declaration;
          deleting it broke every use of <TeX text="$\zeta$" />.
        </li>
      </ul>

      <h2>3. Testing the English summaries</h2>
      <p>
        Lean cannot check English, so the summaries are tested instead, and every test has a control that shows it can
        fail.
      </p>
      {d.match && (
        <section className="example">
          <h3>Can the summary tell the real statement from a near miss?</h3>
          <p>
            A separate AI judge sees only the summary of <code>{d.match.decl}</code> and one statement, and must say
            whether they match. Summary: "<TeX text={d.match.summary} />"
          </p>
          <ul>
            <li>
              Real statement, judged a match ✓<pre>{d.match.real}</pre>
            </li>
            {d.match.altered.map((m) => (
              <li key={m}>
                Altered by one symbol, judged not a match ✓<pre>{m}</pre>
              </li>
            ))}
          </ul>
          <p className="muted">
            Control: the same judge is shown another result's summary with this statement; it must say no. A test where
            the control also passes measures nothing, and we dropped one such test (multiple choice).
          </p>
        </section>
      )}
      {d.counterfeit && (
        <section className="example">
          <h3>Does the summary trust the name?</h3>
          <p>
            We wrote results whose names suggest a famous fact but whose statements say something else. Here{" "}
            <code>{d.counterfeit.decl}</code> sounds like "<TeX text="$(a-b)+b = a$" />", but for natural numbers
            (where subtraction stops at 0) the statement is <code>{d.counterfeit.statement}</code>. The summary said:
          </p>
          <blockquote>
            <TeX text={d.counterfeit.intuition} />
          </blockquote>
        </section>
      )}
      <ul>
        <li>
          <strong>Blind summaries:</strong> names and comments are removed and the summary is written again; it must still
          match the statement.
        </li>
        <li>
          <strong>Mechanical checks:</strong> every lemma a summary says it uses must really be used, and every hypothesis
          it names must exist.
        </li>
        <li>
          <strong>Blueprint:</strong> for Strong PNT, the project's plan (which it says humans provided) describes each result; it is the
          answer key.
        </li>
      </ul>
      <Glossary />
      <p className="muted">Details and all numbers: learn/06, learn/07 and learn/08 in the repository.</p>
    </div>
  );
}
