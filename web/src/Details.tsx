import katex from "katex";
import { useState } from "react";
import type { Decl } from "./types";
import { lineDiff, withProof } from "./diff";

// The proof as written first; a button switches to the compressed version,
// shown as a diff: cut lines greyed and struck through, new lines in green.
export function ProofView({ d }: { d: Decl }) {
  const [compressed, setCompressed] = useState(false);
  const c = d.compressed;
  if (!d.source) return null;
  if (!c?.proof)
    return (
      <pre className="proof">{d.source}</pre>
    );
  const lines = lineDiff(d.source, withProof(d.source, c.proof));
  const cut = lines.filter((l) => l.kind === "removed").length;
  const added = lines.filter((l) => l.kind === "added").length;
  return (
    <div>
      <div className="proof-bar">
        <button className={!compressed ? "on" : ""} onClick={() => setCompressed(false)}>
          As written ({c.old_lines} lines)
        </button>
        <button className={compressed ? "on" : ""} onClick={() => setCompressed(true)}>
          Compressed ({c.new_lines} lines)
        </button>
        <span className="muted">
          {c.source === "duplicate" ? "reuses an identical lemma" : "AI rewrite"}; Lean checked it proves the same
          statement with no new assumptions
        </span>
      </div>
      {!compressed ? (
        <pre className="proof">{d.source}</pre>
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
        </>
      )}
    </div>
  );
}

// Render $..$, $$..$$, \(..\) and \[..\] with KaTeX; everything else is text.
export function TeX({ text }: { text: string }) {
  const parts = text.split(/(\$\$[\s\S]+?\$\$|\$[^$]+?\$|\\\([\s\S]+?\\\)|\\\[[\s\S]+?\\\])/);
  return (
    <>
      {parts.map((p, i) => {
        const display = p.startsWith("$$") || p.startsWith("\\[");
        const inline = !display && (p.startsWith("$") || p.startsWith("\\("));
        if (!display && !inline) return <span key={i}>{p}</span>;
        const body = display ? p.slice(2, -2) : p.startsWith("$") ? p.slice(1, -1) : p.slice(2, -2);
        const html = katex.renderToString(body, { displayMode: display, throwOnError: false });
        return <span key={i} dangerouslySetInnerHTML={{ __html: html }} />;
      })}
    </>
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
              <TeX text={s.statement_latex} />
            </p>
          )}
          {s.intuition && <p>{s.intuition}</p>}
          {s.idea && (
            <p>
              <em>Proof idea.</em> {s.idea}
            </p>
          )}
          {!!s.ingredients?.length && (
            <>
              <h4>Ingredients</h4>
              <ul>
                {s.ingredients.map((x) => (
                  <li key={x.name}>
                    {byId.has(x.name) ? <a onClick={() => go(x.name)}>{x.name}</a> : <code>{x.name}</code>} — {x.role}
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
                    <code>{x.name}</code> — {x.role}
                  </li>
                ))}
              </ul>
            </>
          )}
        </>
      )}

      {d.blueprint && (
        <>
          <h3>Blueprint {d.blueprint.kind}</h3>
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
