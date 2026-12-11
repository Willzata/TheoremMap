import { TeX } from "./tex";
export { TeX };
import { createContext, useContext, useState } from "react";

// Who wrote the proofs of the current project ("AI" or "people"), for labels.
export const AuthorContext = createContext<string | undefined>(undefined);
import type { Decl } from "./types";
import { lineDiff, withProof } from "./diff";

// The proof as written first; a button switches to the compressed version,
// shown as a diff: cut lines greyed and struck through, new lines in green.
// A proof as written, with a button to switch to a rewritten version shown
// as a diff: cut lines greyed and struck through, new lines in green.
export function ProofCompare({
  source,
  proof,
  before,
  after,
  note,
}: {
  source: string; // the declaration as written
  proof: string; // the new proof body (after :=)
  before: string; // button label for the original
  after: string; // button label for the rewrite
  note?: string;
}) {
  const [showNew, setShowNew] = useState(false);
  const lines = lineDiff(source, withProof(source, proof));
  const cut = lines.filter((l) => l.kind === "removed").length;
  const added = lines.filter((l) => l.kind === "added").length;
  return (
    <div>
      <div className="proof-bar">
        <button className={!showNew ? "on" : ""} onClick={() => setShowNew(false)}>
          {before}
        </button>
        <button className={showNew ? "on" : ""} onClick={() => setShowNew(true)}>
          {after}
        </button>
        {showNew && (
          <button
            className="copy"
            onClick={() => navigator.clipboard.writeText(withProof(source, proof))}
            title="copy the whole shortened declaration, ready to paste into the Lean file"
          >
            copy
          </button>
        )}
        {note && <span className="muted">{note}</span>}
      </div>
      {!showNew ? (
        <>
          <pre className="proof">{source}</pre>
          {source.split("\n").length > 30 && (
            <div className="scroll-hint">{source.split("\n").length} lines · scroll inside the box for the rest ↓</div>
          )}
        </>
      ) : (
        <>
          <div className="muted">
            {cut} lines cut (grey, struck through), {added} new lines (green)
          </div>
          <pre className="proof diff">
            {lines.map((l, i) => (
              <div key={i} className={`dl ${l.kind}`}>
                {l.text || " "}
              </div>
            ))}
          </pre>
          {lines.length > 30 && <div className="scroll-hint">{lines.length} lines · scroll inside the box for the rest ↓</div>}
        </>
      )}
    </div>
  );
}

export function ProofView({ d }: { d: Decl }) {
  const author = useContext(AuthorContext);
  const kind = author === "people" ? "Proof" : "AI Proof";
  const c = d.compressed;
  if (!d.source) return null;
  if (!c?.proof) return <pre className="proof">{d.source}</pre>;
  return (
    <ProofCompare
      source={d.source}
      proof={c.proof}
      before={`Original ${kind} (${c.old_lines} lines)`}
      after={`Compressed ${kind} (${c.new_lines} lines)`}
      note={`${c.source === "duplicate" ? "reuses an identical lemma" : "AI rewrite"}; Lean checked it proves the same statement with no new assumptions`}
    />
  );
}


function Names({ names, go, byId }: { names: string[]; go: (id: string) => void; byId: Map<string, Decl> }) {
  if (!names.length) return <p className="muted">none</p>;
  return (
    <ul className="names">
      {names.map((n) => (
        <li key={n}>
          <a onClick={() => go(n)} className={byId.get(n)?.status}>
            {n}
          </a>
        </li>
      ))}
    </ul>
  );
}

export default function Details({ decl: d, go, byId }: { decl: Decl; go: (id: string) => void; byId: Map<string, Decl> }) {
  const s = d.summary;
  return (
    <aside>
      <h2>{d.id}</h2>
      <p className="muted">
        {d.kind} in {d.module} · {d.lines} lines · {d.blast} declarations depend on it · depth {d.depth}
      </p>
      {d.flags.length > 0 && (
        <p>
          {d.flags.map((f) => (
            <span key={f} className={"chip " + d.status}>
              {f}
            </span>
          ))}
        </p>
      )}

      <h3>Lean statement</h3>
      <pre>{d.type}</pre>

      {s && (
        <>
          <h3>
            Summary <span className="muted">(AI, checked by the evals, not by Lean)</span>
          </h3>
          {s.statement_latex && (
            <p>
              <TeX text={s.statement_latex} math />
            </p>
          )}
          {s.intuition && <p><TeX text={s.intuition} /></p>}
          {s.idea && (
            <p>
              <em>Proof idea.</em> <TeX text={s.idea} />
            </p>
          )}
          {!!s.ingredients?.length && (
            <>
              <h4>Ingredients</h4>
              <ul>
                {s.ingredients.map((x) => (
                  <li key={x.name}>
                    {byId.has(x.name) ? <a onClick={() => go(x.name)}>{x.name}</a> : <code>{x.name}</code>} — <TeX text={x.role} />
                  </li>
                ))}
              </ul>
            </>
          )}
          {!!s.hypotheses?.length && (
            <>
              <h4>Hypotheses</h4>
              <ul>
                {s.hypotheses.map((x) => (
                  <li key={x.name}>
                    <code>{x.name}</code> — <TeX text={x.role} />
                  </li>
                ))}
              </ul>
            </>
          )}
        </>
      )}

      {d.blueprint && (
        <>
          <h3>
            Blueprint {d.blueprint.kind}{" "}
            {d.blueprint.url && (
              <a href={d.blueprint.url} target="_blank" rel="noreferrer" className="muted">
                open in the blueprint ↗
              </a>
            )}
          </h3>
          <p className="def">This result's entry in the project's blueprint (its plan in ordinary maths notation).</p>
          {d.drift && (
            <p className={d.drift.verdict === "same" ? "ok" : "warn"}>
              Lean vs blueprint: <strong>{d.drift.verdict ?? "unparsed"}</strong>
              {d.drift.reason && ` — ${d.drift.reason}`}
            </p>
          )}
          {d.blueprint.statement && (
            <p className="bp">
              <TeX text={d.blueprint.statement} />
            </p>
          )}
        </>
      )}

      {d.source && (
        <>
          <h3>Proof</h3>
          <ProofView d={d} />
        </>
      )}

      <h3>Uses ({d.deps.length})</h3>
      <Names names={d.deps} go={go} byId={byId} />
      <h3>Used by ({d.users.length})</h3>
      <Names names={d.users} go={go} byId={byId} />
    </aside>
  );
}
