import { useState } from "react";
import type { Bundle, Decl } from "./types";
import { TeX } from "./Details";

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
}: {
  id: string;
  byId: Map<string, Decl>;
  weight: (id: string) => number;
  open: Set<string>;
  toggle: (key: string) => void;
  showOnMap: (id: string) => void;
  depth: number;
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
        <div className="card-title">{headline(d)}</div>
        <div className="card-badges">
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
          <TeX text={s.statement_latex} />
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
        <button onClick={() => toggle(key("lean"))}>Lean</button>
        <button onClick={() => showOnMap(id)}>show on map</button>
        <span className="card-name">{id}</span>
      </div>
      {open.has(key("idea")) && s?.idea && <p className="card-idea">{s.idea}</p>}
      {open.has(key("lean")) && (
        <>
          <pre className="card-lean">{d.type}</pre>
          {d.compressed?.proof && (
            <>
              <div className="muted">compressed proof</div>
              <pre className="card-lean">{d.compressed.proof}</pre>
            </>
          )}
          {d.source && (
            <details>
              <summary>original source ({d.lines} lines)</summary>
              <pre className="card-lean">{d.source}</pre>
            </details>
          )}
        </>
      )}
      {expanded && (
        <div className="card-kids">
          {main.map((x) => (
            <Card key={x} {...{ id: x, byId, weight, open, toggle, showOnMap, depth: depth + 1 }} />
          ))}
          {routine.length > 0 &&
            (open.has(key("routine")) ? (
              routine.map((x) => (
                <Card key={x} {...{ id: x, byId, weight, open, toggle, showOnMap, depth: depth + 1 }} />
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

export default function Outline({
  bundle,
  byId,
  showOnMap,
}: {
  bundle: Bundle;
  byId: Map<string, Decl>;
  showOnMap: (id: string) => void;
}) {
  const [open, setOpen] = useState<Set<string>>(new Set([`${bundle.root}|kids`]));
  const toggle = (k: string) =>
    setOpen((o) => {
      const n = new Set(o);
      n.has(k) ? n.delete(k) : n.add(k);
      return n;
    });
  const weight = weightOf(byId);
  const story = bundle.story;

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
  return (
    <div className="outline">
      {story?.steps?.length ? (
        <section className="story">
          <h2>{story.title ?? "How the proof works"}</h2>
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
                  <a
                    key={n}
                    className="step-ref"
                    onClick={() => reveal(n)}
                    title="open this result in the outline below"
                  >
                    {n}
                  </a>
                ))}
              </li>
            ))}
          </ol>
          <p className="muted">
            Written by AI from the checked statements and summaries of the results it cites
            {story.check && !story.check.ok && " (warning: it cites names outside the selected steps)"}.
          </p>
        </section>
      ) : (
        <p className="muted">No walkthrough yet: run `theoremmap story` for this proof.</p>
      )}
      <h2>The main result and what it rests on</h2>
      <Card {...{ id: bundle.root, byId, weight, open, toggle, showOnMap, depth: 0 }} />
    </div>
  );
}
