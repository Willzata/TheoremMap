import { useEffect, useMemo, useState } from "react";
import {
  Background,
  Controls,
  Handle,
  MiniMap,
  Position,
  ReactFlow,
  useReactFlow,
  type Edge,
  type Node,
  type NodeProps,
  MarkerType,
} from "@xyflow/react";
import type { Bundle, Decl } from "./types";
import Details, { AuthorContext } from "./Details";
import Outline from "./Outline";
import Checks from "./Checks";
import Meta from "./Meta";
import { TeX } from "./tex";

const COLOR = { red: "#d64545", amber: "#d99a1e", green: "#3f9b5a" };

type Highlight = "none" | "flagged" | "compressed" | "drift" | "summarised" | `lens:${string}`;

function matches(d: Decl, h: Highlight): boolean {
  switch (h) {
    case "none":
      return true;
    case "flagged":
      return d.status !== "green";
    case "compressed":
      return !!d.compressed;
    case "drift":
      return !!d.drift && d.drift.verdict !== "same";
    case "summarised":
      return !!d.summary;
    default:
      return !!d.lenses?.includes(h.slice(5));
  }
}

type Role = "self" | "up" | "down" | null;
type ColourBy = "status" | "topic";
type DeclNode = Node<{ decl: Decl; dim: boolean; role: Role; colourBy: ColourBy }, "decl">;

export function topicColour(t: number | null | undefined, light = true): string {
  if (t == null) return light ? "#fff" : "#999";
  const hue = (t * 137.508) % 360; // golden angle: neighbouring ids get distant hues
  return light ? `hsl(${hue} 65% 90%)` : `hsl(${hue} 55% 45%)`;
}

// Width grows with how much rests on a declaration (log scale, capped so
// boxes in a row do not overlap at the layout's 220px spacing).
const widthOf = (d: Decl) => Math.min(210, 150 + 14 * Math.log2(1 + d.blast));

const ROLE_RING = { self: "0 0 0 3px #1a5fb4", up: "0 0 0 3px #3b82f6", down: "0 0 0 3px #f08c00" };

function DeclBox({ data, selected }: NodeProps<DeclNode>) {
  const d = data.decl;
  return (
    <div
      className={"decl" + (selected ? " selected" : "")}
      style={{
        borderLeftColor: COLOR[d.status],
        opacity: data.dim ? 0.12 : 1,
        width: widthOf(d),
        background: data.colourBy === "topic" ? topicColour(d.cluster) : "#fff",
        boxShadow: data.role ? ROLE_RING[data.role] : undefined,
      }}
      title={d.summary?.intuition ?? d.id}
    >
      <Handle type="target" position={Position.Top} />
      <div className="decl-name">{d.id}</div>
      <div className="decl-meta">
        {d.kind} · {d.lines} lines · used by {d.blast}
        {d.compressed && " · ✂"}
        {d.drift && d.drift.verdict !== "same" && " · ≠bp"}
      </div>
      <Handle type="source" position={Position.Bottom} />
    </div>
  );
}

type TopicNode = Node<{ title: string; size: number; id: number; summary: string; main?: boolean; needed?: number; dim?: boolean }, "topic">;

function TopicBox({ data }: NodeProps<TopicNode>) {
  return (
    <div
      className={"topicbox" + (data.main ? " main" : "") + (data.needed === 0 ? " unused" : "")}
      style={{ background: topicColour(data.id), opacity: data.dim ? 0.25 : 1 }}
      title="click to see the results in this topic"
    >
      {data.main && <div className="topic-flag">contains the main result</div>}
      {data.needed === 0 && <div className="topic-flag">not used by the main result</div>}
      <Handle type="target" position={Position.Top} />
      <div className="topic-title"><TeX text={data.title} /></div>
      <div className="topic-size">{data.size} results · click to open</div>
      <div className="topic-summary"><TeX text={data.summary} /></div>
      <Handle type="source" position={Position.Bottom} />
    </div>
  );
}


const nodeTypes = { decl: DeclBox, topic: TopicBox };

function reach(byId: Map<string, Decl>, start: string, dir: "deps" | "users" = "deps"): Set<string> {
  const seen = new Set([start]);
  const queue = [start];
  while (queue.length) {
    for (const v of byId.get(queue.pop()!)![dir]) {
      if (!byId.has(v)) continue;
      if (!seen.has(v)) {
        seen.add(v);
        queue.push(v);
      }
    }
  }
  return seen;
}

export default function App() {
  const [datasets, setDatasets] = useState<string[]>([]);
  const [name, setName] = useState(new URLSearchParams(location.search).get("data") ?? "");
  const [bundle, setBundle] = useState<Bundle | null>(null);
  const [selected, setSelected] = useState<string | null>(null);
  const [focus, setFocus] = useState(false);
  const [highlight, setHighlight] = useState<Highlight>("none");
  const [query, setQuery] = useState("");
  const [view, setView] = useState<"outline" | "map" | "checks" | "meta">("outline");
  const [pending, setPending] = useState<string | null>(null);
  const [hovered, setHovered] = useState<string | null>(null);
  const [colourBy, setColourBy] = useState<ColourBy>("status");
  // Which level of the map is shown. Chosen by the user, never by zoom:
  // zooming in to read a box must not change what is on screen.
  const [level, setLevel] = useState<"topics" | "results">("results");
  const [topicFilter, setTopicFilter] = useState<number | null>(null);
  const flow = useReactFlow();

  useEffect(() => {
    fetch("/data/index.json")
      .then((r) => r.json())
      .then((xs: string[]) => {
        setDatasets(xs);
        if (!name && xs.length) setName(xs[0]);
      });
  }, []);

  useEffect(() => {
    if (!name) return;
    history.replaceState(null, "", `?data=${name}`);
    setBundle(null);
    setSelected(null);
    setFocus(false);
    setTopicFilter(null);
    fetch(`/data/${name}.json`)
      .then((r) => r.json())
      .then((b: Bundle) => {
        setLevel(b.clusters?.length && b.nodes.length > 300 ? "topics" : "results");
        setBundle(b);
      });
  }, [name]);

  const byId = useMemo(() => new Map(bundle?.nodes.map((d) => [d.id, d]) ?? []), [bundle]);

  const visible = useMemo(() => {
    if (!bundle) return new Set<string>();
    if (focus && selected) return reach(byId, selected);
    if (topicFilter != null) return new Set(bundle.nodes.filter((d) => d.cluster === topicFilter).map((d) => d.id));
    return new Set(bundle.nodes.map((d) => d.id));
  }, [bundle, byId, focus, selected, topicFilter]);

  // Hovering lights up what a declaration relies on (blue) and what relies
  // on it (orange); everything else fades.
  const lit = useMemo(() => {
    if (!hovered || !byId.has(hovered)) return null;
    return { up: reach(byId, hovered, "deps"), down: reach(byId, hovered, "users") };
  }, [hovered, byId]);

  const topicView = level === "topics" && !focus && !!bundle?.clusters?.length;

  // Topic map: layered with the main result's topic on top; arrows point from
  // a topic to the topic that uses it ("feeds into") and carry the bridge
  // lemma's name. Hovering a topic keeps only its own arrows.
  const [hoverTopic, setHoverTopic] = useState<number | null>(null);
  const flow2 = bundle?.report?.topic_flow;
  const topicNodes: TopicNode[] = useMemo(() => {
    if (!bundle?.clusters?.length || !flow2) return [];
    const byTopic = new Map(bundle.clusters.map((t) => [t.id, t]));
    return flow2.nodes.map((n) => {
      const t = byTopic.get(n.id)!;
      return {
        id: `topic-${t.id}`,
        type: "topic" as const,
        position: { x: n.x, y: n.y },
        data: { title: t.title, size: t.size, id: t.id, summary: t.summary, main: n.main, needed: n.needed,
                dim: hoverTopic != null && hoverTopic !== t.id &&
                  !flow2.edges.some((e) => (e.from === hoverTopic && e.to === t.id) || (e.to === hoverTopic && e.from === t.id)) },
      };
    });
  }, [bundle, flow2, hoverTopic]);

  const topicEdges: Edge[] = useMemo(() => {
    if (!flow2) return [];
    return flow2.edges
      .filter((e) => hoverTopic == null || e.from === hoverTopic || e.to === hoverTopic)
      .map((e) => {
        const bridge = e.bridges[0];
        const label = bridge ? `${bridge}${e.weight > 1 ? ` +${e.weight - 1}` : ""}` : `${e.weight}`;
        return {
          id: `t${e.from}->${e.to}`,
          source: `topic-${e.to}`, // the topic that is used ...
          target: `topic-${e.from}`, // ... feeds into the topic that uses it
          label,
          labelStyle: { fontSize: 10, fill: "#333" },
          labelBgStyle: { fill: "#fff", fillOpacity: 0.85 },
          markerEnd: { type: MarkerType.ArrowClosed, width: 16, height: 16, color: "#666" },
          style: { strokeWidth: Math.min(7, 1 + 1.5 * Math.log2(e.weight)), stroke: "#666" },
        };
      });
  }, [flow2, hoverTopic]);

  const nodes: DeclNode[] = useMemo(
    () =>
      (bundle?.nodes ?? [])
        .filter((d) => visible.has(d.id))
        .map((d) => {
          let role: Role = null;
          if (lit) role = d.id === hovered ? "self" : lit.up.has(d.id) ? "up" : lit.down.has(d.id) ? "down" : null;
          return {
            id: d.id,
            type: "decl" as const,
            position: { x: d.x, y: d.y },
            data: { decl: d, dim: lit ? role === null : !matches(d, highlight), role, colourBy },
            selected: d.id === selected,
          };
        }),
    [bundle, visible, highlight, selected, lit, hovered, colourBy],
  );

  // All edges inside a focused subgraph; otherwise only the selected node's,
  // since thousands of edges at once are unreadable.
  const edges: Edge[] = useMemo(() => {
    if (!bundle) return [];
    const out: Edge[] = [];
    const add = (user: string, dep: string, hot: boolean) =>
      out.push({
        id: `${user}->${dep}`,
        source: user,
        target: dep,
        style: { stroke: hot ? "#333" : "#bbb", strokeWidth: hot ? 1.5 : 1 },
      });
    if (focus && selected) {
      for (const u of visible)
        for (const v of byId.get(u)!.deps) if (visible.has(v)) add(u, v, u === selected);
    } else if (selected) {
      const d = byId.get(selected)!;
      d.deps.forEach((v) => add(selected, v, true));
      d.users.forEach((u) => add(u, selected, true));
    }
    return out;
  }, [bundle, byId, visible, focus, selected]);

  useEffect(() => {
    if (view !== "map") return;
    if (pending) {
      const id = pending;
      setPending(null);
      setTimeout(() => go(id), 50);
    } else flow.fitView({ duration: 300 });
  }, [bundle, focus, view, level, topicFilter]);

  function go(id: string) {
    const d = byId.get(id);
    if (!d) return;
    if (focus && !visible.has(id)) setFocus(false);
    if (topicFilter != null && d.cluster !== topicFilter) setTopicFilter(null);
    setLevel("results");
    setSelected(id);
    flow.setCenter(d.x + 90, d.y + 25, { zoom: 1, duration: 400 });
  }

  const counts = useMemo(() => {
    const c = { red: 0, amber: 0, green: 0, compressed: 0, drift: 0, summarised: 0, linesBefore: 0, linesAfter: 0, lines: 0 };
    for (const d of bundle?.nodes ?? []) {
      c[d.status]++;
      c.lines += d.lines;
      if (d.compressed) {
        c.compressed++;
        c.linesBefore += d.compressed.old_lines;
        c.linesAfter += d.compressed.new_lines;
      }
      if (d.drift && d.drift.verdict !== "same") c.drift++;
      if (d.summary) c.summarised++;
    }
    return c;
  }, [bundle]);

  return (
    <AuthorContext.Provider value={bundle?.report?.written_by}>
    <div className="app">
      <header>
        <strong>TheoremMap</strong>
        <select value={name} onChange={(e) => setName(e.target.value)}>
          {datasets.map((x) => (
            <option key={x}>{x}</option>
          ))}
        </select>
        {bundle && (
          <span className="counts">
            {bundle.nodes.length} declarations · <span style={{ color: COLOR.red }}>{counts.red} red</span> ·{" "}
            <span style={{ color: COLOR.amber }}>{counts.amber} amber</span> · {counts.compressed} compressed ·{" "}
            {bundle.nodes.some((d) => d.blueprint) && `${counts.drift} differ from blueprint · `}
            {counts.summarised} summarised
          </span>
        )}
        {bundle && (
          <span className="progress" title="how much of this proof has been summarised and compressed">
            summarised <span className="bar"><span style={{ width: `${(100 * counts.summarised) / bundle.nodes.length}%` }} /></span>
            {Math.round((100 * counts.summarised) / bundle.nodes.length)}%
            {counts.compressed > 0 && (
              <>
                {" "}· proof lines saved {(counts.linesBefore - counts.linesAfter).toLocaleString()} of{" "}
                {counts.lines.toLocaleString()} ({Math.round((100 * (counts.linesBefore - counts.linesAfter)) / counts.lines)}%)
              </>
            )}
          </span>
        )}
        <span className="tabs">
          <button className={view === "outline" ? "on" : ""} onClick={() => setView("outline")}>
            Outline
          </button>
          <button className={view === "map" ? "on" : ""} onClick={() => setView("map")}>
            Map
          </button>
          <button className={view === "checks" ? "on" : ""} onClick={() => setView("checks")}>
            How we check
          </button>
          <button className={view === "meta" ? "on" : ""} onClick={() => setView("meta")}>
            Across proofs
          </button>
        </span>
        {view === "map" && (
          <>
        {!!bundle?.clusters?.length && (
          <span className="tabs">
            <button className={level === "topics" ? "on" : ""} onClick={() => { setLevel("topics"); setTopicFilter(null); }}>
              Topics
            </button>
            <button className={level === "results" ? "on" : ""} onClick={() => setLevel("results")}>
              All results
            </button>
          </span>
        )}
        {topicFilter != null && level === "results" && (
          <span className="chip-filter">
            topic: <TeX text={bundle?.clusters?.find((t) => t.id === topicFilter)?.title ?? ""} />{" "}
            <a onClick={() => setTopicFilter(null)} title="show every result">✕</a>
          </span>
        )}
        <label>
          highlight{" "}
          <select value={highlight} onChange={(e) => setHighlight(e.target.value as Highlight)}>
            <option value="none">all</option>
            <option value="flagged">flagged</option>
            <option value="compressed">compressed</option>
            <option value="drift">blueprint drift</option>
            <option value="summarised">summarised</option>
            {bundle?.report?.lenses?.map((l) => (
              <option key={l.key} value={`lens:${l.key}`}>
                concept: {l.concept} ({l.count})
              </option>
            ))}
          </select>
        </label>
        <label>
          colour{" "}
          <select value={colourBy} onChange={(e) => setColourBy(e.target.value as ColourBy)}>
            <option value="status">by audit status</option>
            <option value="topic" disabled={!bundle?.clusters?.length}>
              by topic
            </option>
          </select>
        </label>
        <span className="legend">
          hover: <span style={{ color: "#3b82f6" }}>■ uses</span> <span style={{ color: "#f08c00" }}>■ used by</span>
        </span>
        <label>
          <input type="checkbox" checked={focus} disabled={!selected} onChange={(e) => setFocus(e.target.checked)} />{" "}
          only what the selection uses
        </label>
        <form
          onSubmit={(e) => {
            e.preventDefault();
            go(query.trim());
          }}
        >
          <input list="names" placeholder="go to declaration" value={query} onChange={(e) => setQuery(e.target.value)} />
          <datalist id="names">
            {bundle?.nodes.map((d) => (
              <option key={d.id} value={d.id} />
            ))}
          </datalist>
        </form>
          </>
        )}
      </header>
      {view === "meta" && (
        <main className="outline-main">
          <Meta />
        </main>
      )}
      {view === "checks" && (
        <main className="outline-main">
          <Checks bundle={bundle} />
        </main>
      )}
      {view === "outline" && bundle && (
        <main className="outline-main">
          <Outline
            key={bundle.name}
            bundle={bundle}
            byId={byId}
            onChecks={() => setView("checks")}
            showOnMap={(id) => {
              setPending(id);
              setView("map");
            }}
          />
        </main>
      )}
      {view === "map" && (
      <main>
        <div className="graph">
          {topicView && flow2 && (
            <div className="map-caption">
              <strong>How the topics fit together.</strong> Each box is a group of results that mostly use each other.
              Only {flow2.links_between_topics} of {flow2.links_total.toLocaleString()} links cross between topics, so
              each arrow is a real bridge: it is labelled with the lemma that carries a result from one topic into the
              next ("+N" = more lemmas). The topic containing the main result is at the top. Hover a topic to see only
              its arrows; click it to open its results.
            </div>
          )}
          <ReactFlow
            nodes={topicView ? (topicNodes as unknown as DeclNode[]) : nodes}
            edges={topicView ? topicEdges : edges}
            nodeTypes={nodeTypes}
            onNodeClick={(_, n) => {
              if ((n.type as string) === "topic") {
                setTopicFilter((n as unknown as TopicNode).data.id);
                setLevel("results");
              }
              else setSelected(n.id);
            }}
            onNodeMouseEnter={(_, n) =>
              (n.type as string) === "topic"
                ? setHoverTopic((n as unknown as TopicNode).data.id)
                : setHovered(n.id)
            }
            onNodeMouseLeave={() => {
              setHovered(null);
              setHoverTopic(null);
            }}
            onPaneClick={() => !focus && setSelected(null)}
            nodesDraggable={false}
            nodesConnectable={false}
            onlyRenderVisibleElements
            minZoom={0.02}
            fitView
          >
            <Background />
            <Controls />
            <MiniMap
              nodeColor={(n) => {
                if ((n.type as string) === "topic") return topicColour((n as unknown as TopicNode).data.id, false);
                const d = (n as DeclNode).data.decl;
                return colourBy === "topic" ? topicColour(d.cluster, false) : COLOR[d.status];
              }}
              pannable
              zoomable
            />
          </ReactFlow>
        </div>
        {selected && byId.get(selected) && <Details decl={byId.get(selected)!} go={go} byId={byId} />}
      </main>
      )}
    </div>
    </AuthorContext.Provider>
  );
}
