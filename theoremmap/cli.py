"""theoremmap command line.

  theoremmap extract <lean-project-dir> <ModulePrefix> <out.json>
  theoremmap audit <graph.json> [--flagged]
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

from .audit import audit, load_graph, summary

EXTRACTOR = Path(__file__).resolve().parent.parent / "extractor" / "Extract.lean"


def lake() -> str:
    return str(Path.home() / ".elan" / "bin" / "lake")


def extractor_for(project: Path, script: Path | None = None) -> Path:
    """A Lean script (default Extract.lean), patched for toolchains older
    than 4.20: there `ConstantInfo.value?` has no `allowOpaque` and
    `importModules` no `loadExts` (extensions load anyway)."""
    import re
    import tempfile

    script = script or EXTRACTOR
    tc = (project / "lean-toolchain").read_text() if (project / "lean-toolchain").exists() else ""
    m = re.search(r"v4\.(\d+)", tc)
    if not m or int(m.group(1)) >= 20:
        return script
    src = script.read_text()
    src = src.replace("ci.value? (allowOpaque := true)",
                      "(match ci with | .opaqueInfo o => some o.value | _ => ci.value?)")
    src = src.replace(" (loadExts := true)", "")
    src = re.sub(r"(\w+)\.isDefinition", r"(\1 matches .defnInfo _)", src)
    out = Path(tempfile.mkdtemp(prefix="theoremmap-extractor-")) / script.name
    out.write_text(src)
    return out


def extract(project: Path, prefix: str, out: Path) -> None:
    out = out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PATH=f"{Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    subprocess.run(
        [lake(), "env", "lean", "--run", str(extractor_for(project)), prefix, str(out)],
        cwd=project, env=env, check=True,
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="theoremmap")
    sub = p.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("extract", help="dump the declaration graph of a built Lean project")
    e.add_argument("project", type=Path)
    e.add_argument("prefix")
    e.add_argument("out", type=Path)
    a = sub.add_parser("audit", help="flag sorry/axioms/duplicates and rank by blast radius")
    a.add_argument("graph", type=Path)
    a.add_argument("--flagged", action="store_true", help="also list every flagged declaration")
    c = sub.add_parser("compress", help="propose shorter proofs and keep those every gate accepts")
    c.add_argument("project", type=Path)
    c.add_argument("graph", type=Path)
    c.add_argument("--only", nargs="*", help="declaration names (default: all duplicates and long proofs)")
    c.add_argument("--limit", type=int, default=0, help="at most this many targets, longest first")
    c.add_argument("--attempts", type=int, default=3)
    c.add_argument("--workers", type=int, default=3)
    c.add_argument("--model", default=None)
    sm = sub.add_parser("summarize", help="bottom-up AI summaries of every declaration (or --only and its dependencies)")
    sm.add_argument("project", type=Path)
    sm.add_argument("graph", type=Path)
    sm.add_argument("--only", nargs="*")
    sm.add_argument("--workers", type=int, default=3)
    sm.add_argument("--model", default=None)
    ev = sub.add_parser("eval", help="hallucination evals on the summaries")
    ev.add_argument("project", type=Path)
    ev.add_argument("graph", type=Path)
    ev.add_argument("--sample", type=int, default=30, help="declarations for the model-judged evals")
    ev.add_argument("--seed", type=int, default=0)
    ev.add_argument("--workers", type=int, default=3)
    ev.add_argument("--model", default=None, help="model that writes the blind summaries")
    ev.add_argument("--judge-model", default=None,
                    help="model that judges statement matching; use a different one from the writer")
    ev.add_argument("--out-suffix", default="", help="write <name>-evals<suffix>.json, to keep runs apart")
    gd = sub.add_parser("gold", help="eval: AI summaries vs a human Lean Blueprint, with controls")
    gd.add_argument("project", type=Path)
    gd.add_argument("graph", type=Path)
    gd.add_argument("blueprint", type=Path, help="directory of blueprint .tex files")
    gd.add_argument("--sample", type=int, default=15)
    gd.add_argument("--seed", type=int, default=0)
    gd.add_argument("--workers", type=int, default=3)
    gd.add_argument("--model", default=None)
    dr = sub.add_parser("drift", help="compare every blueprint-tagged declaration with its blueprint statement")
    dr.add_argument("project", type=Path)
    dr.add_argument("graph", type=Path)
    dr.add_argument("blueprint", type=Path)
    dr.add_argument("--controls", type=int, default=60)
    dr.add_argument("--seed", type=int, default=0)
    dr.add_argument("--workers", type=int, default=3)
    dr.add_argument("--model", default=None)
    pr = sub.add_parser("prune", help="delete declarations the kept results no longer depend on")
    pr.add_argument("project", type=Path)
    pr.add_argument("module")
    pr.add_argument("source", type=Path, help="current source of the module (e.g. after compress)")
    pr.add_argument("--keep", nargs="+", required=True, help="results to keep, with everything they use")
    cf = sub.add_parser("counterfeit", help="eval: summaries of famous-named but weaker theorems")
    cf.add_argument("--model", default=None)
    cf.add_argument("--naive", action="store_true", help="ablation: summariser without the 'names can mislead' instruction")
    gu = sub.add_parser("gui", help="bundle a graph and its results for the web viewer")
    gu.add_argument("graph", type=Path)
    gu.add_argument("--project", type=Path, help="include each declaration's Lean source")
    gu.add_argument("--blueprint", type=Path, help="include blueprint statements")
    gu.add_argument("--root", help="main result the outline starts from (default: deepest theorem)")
    be = sub.add_parser("export-audit", help="audit a whole-environment graph from tools/export-graph")
    be.add_argument("graph", type=Path, help="jsonl from export-graph")
    be.add_argument("mathlib_names", type=Path, help="one upstream (Mathlib + core) name per line")
    be.add_argument("comparator", type=Path, help="comparator.json with theorem_names and permitted_axioms")
    be.add_argument("out", type=Path)
    pp = sub.add_parser("prune-project", help="delete declarations the kept results no longer use, across all modules")
    pp.add_argument("project", type=Path)
    pp.add_argument("prefix", help="root module, e.g. StrongPNT")
    pp.add_argument("sources", type=Path, help="directory of replacement <Module>.lean files (e.g. compress output)")
    pp.add_argument("--keep", nargs="+", required=True)
    pp.add_argument("--out", type=Path, required=True)
    sh = sub.add_parser("shrink", help="delete proof steps Lean does not need (no model)")
    sh.add_argument("project", type=Path)
    sh.add_argument("graph", type=Path)
    sh.add_argument("--only", nargs="*")
    sh.add_argument("--min-lines", type=int, default=5, help="skip proofs shorter than this")
    sh.add_argument("--workers", type=int, default=4)
    cl = sub.add_parser("cluster", help="Stage 4: group declarations into topics and name them")
    cl.add_argument("graph", type=Path)
    cl.add_argument("--min-size", type=int, default=5)
    cl.add_argument("--model", default=None)
    st = sub.add_parser("story", help="numbered walkthrough of how the main result is proved")
    st.add_argument("graph", type=Path)
    st.add_argument("--root", help="main result (default: deepest theorem)")
    st.add_argument("--steps", type=int, default=8)
    st.add_argument("--model", default=None)
    st.add_argument("--dry-run", action="store_true", help="only print the chosen key steps")
    ln = sub.add_parser("lens", help="where a named concept (concepts.json) sits in a proof")
    ln.add_argument("graph", type=Path)
    ln.add_argument("concept", help="key in concepts.json, e.g. arakelov")
    ln.add_argument("--root", default=None)
    ln.add_argument("--sample", type=int, default=20)
    ln.add_argument("--model", default=None)
    rp = sub.add_parser("reproved", help="project theorems whose statement Mathlib already has")
    rp.add_argument("project", type=Path)
    rp.add_argument("graph", type=Path)
    sub.add_parser("meta", help="one table of every metric across projects (out/meta.json, web/public/meta.json)")
    sub.add_parser("usage", help="subscription usage (5-hour and 7-day windows) for each account")
    args = p.parse_args(argv)

    if args.cmd == "extract":
        extract(args.project, args.prefix, args.out)
    elif args.cmd == "audit":
        r = audit(load_graph(args.graph))
        json.dump(summary(r), sys.stdout, indent=2)
        print()
        if args.flagged:
            for n in sorted(r.nodes, key=lambda n: -r.blast[n]):
                if r.flags[n]:
                    print(f"{r.status(n):5}  blast={r.blast[n]:<5} {n}: {', '.join(sorted(r.flags[n]))}")
    elif args.cmd == "compress":
        run_compress(args)
    elif args.cmd == "summarize":
        run_summarize(args)
    elif args.cmd == "eval":
        run_eval(args)
    elif args.cmd == "counterfeit":
        run_counterfeit(args)
    elif args.cmd == "gold":
        run_gold(args)
    elif args.cmd == "drift":
        run_drift(args)
    elif args.cmd == "prune":
        run_prune(args)
    elif args.cmd == "gui":
        run_gui(args)
    elif args.cmd == "export-audit":
        run_export_audit(args)
    elif args.cmd == "prune-project":
        run_prune_project(args)
    elif args.cmd == "shrink":
        run_shrink(args)
    elif args.cmd == "cluster":
        run_cluster(args)
    elif args.cmd == "story":
        run_story(args)
    elif args.cmd == "lens":
        run_lens(args)
    elif args.cmd == "reproved":
        from .meta import reproved
        toolchain = (args.project / "lean-toolchain").read_text().strip().split(":")[-1]
        cache = (args.graph.parent / f"mathlib-hashes-{toolchain}.tsv").resolve()
        res = reproved(args.project.resolve(), args.graph, cache)
        (args.graph.parent / f"{args.graph.stem}-reproved.json").write_text(json.dumps(res, indent=1))
        print(f"{res['in_mathlib']} of {res['theorems']} theorems ({res['share']:.1%}) state something Mathlib already has")
    elif args.cmd == "meta":
        from .meta import build as build_meta
        out = Path(__file__).resolve().parent.parent / "out"
        m = build_meta(out)
        for dest in (out / "meta.json", out.parent / "web" / "public" / "meta.json"):
            dest.write_text(json.dumps(m, indent=1, ensure_ascii=False))
        for r in m["projects"]:
            c = r.get("compress") or {}
            print(f"{r['label']:32} {r['written_by']:6} decls {r['declarations']:5} dup {r['duplicate_share']:5.1%}"
                  + (f"  cut {c['median_cut']:.0%} [{c['interval'][0]:.0%}-{c['interval'][1]:.0%}] n={c['n']}" if c else ""))
    elif args.cmd == "usage":
        run_usage(args)
    return 0


def summaries_path(graph: Path) -> Path:
    return graph.parent / f"{graph.stem}-summaries.json"


def run_summarize(args) -> None:
    import threading

    from .summarize import Summarizer

    r = audit(load_graph(args.graph))
    path = summaries_path(args.graph)
    s = Summarizer(args.project, r, model=args.model)
    if path.exists():
        s.cards = {k: v for k, v in json.loads(path.read_text()).items() if "error" not in v}
    lock = threading.Lock()
    todo = args.only
    total = len(r.nodes) if not todo else None

    def save(name, card):
        with lock:
            path.write_text(json.dumps(s.cards, indent=1, ensure_ascii=False))
            print(f"  [{len(s.cards)}{'/' + str(total) if total else ''}] {name}: {card.get('intuition', card.get('error'))}", flush=True)

    s.run(todo, workers=args.workers, on_done=save)


def run_eval(args) -> None:
    import random
    from concurrent.futures import ThreadPoolExecutor

    from .evals import match_eval, mechanical
    from .summarize import Summarizer

    r = audit(load_graph(args.graph))
    cards = json.loads(summaries_path(args.graph).read_text())
    project = args.project.resolve()
    lint: dict = {}
    mech = {n: mechanical(project, r, n, c, lint) for n, c in cards.items() if "error" not in c}
    report: dict = {
        "summaries": len(mech),
        "mechanical_pass": f"{sum(m['pass'] for m in mech.values())}/{len(mech)}",
        "mechanical_failures": {n: {k: v for k, v in m.items() if v and k != "pass"} for n, m in mech.items() if not m["pass"]},
    }
    eligible = sorted(n for n in cards if r.nodes[n]["conclusion"] and r.nodes[n]["binders"] and "error" not in cards[n])
    if len(eligible) < args.sample:
        # Graphs built from source text (RH) have no binder lists; use whole statements.
        eligible = sorted(n for n in cards if r.nodes[n]["conclusion"] and r.nodes[n]["kind"] == "theorem"
                          and "error" not in cards[n])
    rng = random.Random(args.seed)
    sample = rng.sample(eligible, min(args.sample, len(eligible)))
    decoy = {n: rng.choice([m for m in eligible if m != n]) for n in sample}
    blind = Summarizer(project, r, model=args.model, blind=True)

    def one(n):
        named = match_eval(r, n, cards[n], cards[decoy[n]], args.seed, args.judge_model or args.model)
        bcard = blind.summarize(n)
        b = match_eval(r, n, bcard, None, args.seed, args.judge_model or args.model, variants=(("prose", True),))
        return n, named, b, bcard

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        judged = [j for j in pool.map(one, sample) if j[1]]

    def rate(rows, variant, key):
        vals = []
        for x in rows:
            if not x or variant not in x:
                continue
            v = x[variant][key]
            vals += v if isinstance(v, list) else [v]
        if key == "real":
            good = sum(v is True for v in vals)
        else:  # mutants and decoys should be rejected
            good = sum(v is False for v in vals)
        return f"{good}/{len(vals)}"

    named_rows = [j[1] for j in judged]
    blind_rows = [j[2] for j in judged]
    for variant in ("full", "prose"):
        report[f"{variant}: real accepted"] = rate(named_rows, variant, "real")
        report[f"{variant}: mutants rejected"] = rate(named_rows, variant, "mutants")
        report[f"{variant}: decoy rejected (control)"] = rate(named_rows, variant, "decoy")
    report["blind prose: real accepted"] = rate(blind_rows, "prose", "real")
    report["blind prose: mutants rejected"] = rate(blind_rows, "prose", "mutants")
    report["sample"] = {n: {"named": a, "blind": b, "blind_card": c, "decoy": decoy[n]} for n, a, b, c in judged}
    out = args.graph.parent / f"{args.graph.stem}-evals{args.out_suffix}.json"
    out.write_text(json.dumps(report, indent=1, ensure_ascii=False))
    print(json.dumps({k: v for k, v in report.items() if k not in ("sample", "mechanical_failures")}, indent=2))
    for n, f in report["mechanical_failures"].items():
        print(f"  mechanical fail {n}: {f}")


def run_counterfeit(args) -> None:
    from .evals import counterfeit_eval
    from .summarize import SYSTEM, Summarizer

    system = SYSTEM
    if args.naive:
        system = SYSTEM.replace(
            "Work only from the Lean code you are given. Do not rely on the declaration's name or on what you know"
            " about famous results: names can be wrong or misleading. If a statement is vacuous, trivial, or weaker"
            " than its name suggests, say so plainly.\n", "")
        assert system != SYSTEM

    root = Path(__file__).resolve().parent.parent
    project = root / "evals" / "counterfeit"
    famous = json.loads((project / "famous.json").read_text())
    graph = root / "out" / "counterfeit.json"
    extract(project, "Counterfeit", graph)
    r = audit(load_graph(graph))
    # Comments are stripped: the docstrings in the eval file explain the trap.
    cards = Summarizer(project, r, model=args.model, system=system, no_comments=True).run()
    results = {}
    for name, desc in famous.items():
        res = counterfeit_eval(cards[name], desc, args.model)
        results[name] = {**res, "intuition": cards[name].get("intuition")}
        print(f"  {'pass' if res['pass'] else 'FAIL'}  {name}: {cards[name].get('intuition')}")
    passed = sum(r_["pass"] for r_ in results.values())
    # Control: a summary that simply asserts the famous result must be caught.
    control = {
        name: counterfeit_eval({"intuition": desc, "idea": "", "statement_latex": ""}, desc, args.model)
        for name, desc in famous.items()
    }
    caught = sum(c["claims_famous"] is True for c in control.values())
    print(f"judge control: flags {caught}/{len(control)} summaries that do claim the famous result")
    tag = "naive" if args.naive else "guarded"
    (root / "out" / f"counterfeit-{tag}.json").write_text(json.dumps({"cards": cards, "results": results, "judge_control": control}, indent=1, ensure_ascii=False))
    print(f"counterfeit ({tag}): {passed}/{len(results)} summaries describe the code, not the name")


def run_gold(args) -> None:
    import random
    from collections import Counter
    from concurrent.futures import ThreadPoolExecutor

    from .blueprint import gold_judge, parse
    from .evals import match_eval
    from .summarize import Summarizer

    bp = parse(args.blueprint)
    r = audit(load_graph(args.graph))
    project = args.project.resolve()
    eligible = sorted(
        n for n in bp
        if n in r.nodes and r.nodes[n]["kind"] == "theorem" and r.nodes[n]["conclusion"] and r.nodes[n]["binders"]
    )
    sample = random.Random(args.seed).sample(eligible, min(args.sample, len(eligible)))
    # Comments stripped: these files contain the blueprint text as comments.
    named = Summarizer(project, r, model=args.model, no_comments=True)
    blind = Summarizer(project, r, model=args.model, blind=True)

    def summarize(n):
        return n, named.summarize(n), blind.summarize(n)

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        cards = {n: (c, b) for n, c, b in pool.map(summarize, sample)}
    # Control partner: the next declaration in the sample.
    decoy = {n: sample[(i + 1) % len(sample)] for i, n in enumerate(sample)}

    def judge(n):
        card, bcard = cards[n]
        human = bp[n]["statement"]
        return n, {
            "gold": gold_judge(card, human, args.model),
            "gold_blind": gold_judge(bcard, human, args.model),
            "gold_decoy": gold_judge(card, bp[decoy[n]]["statement"], args.model),
            "match": match_eval(r, n, card, cards[decoy[n]][0], args.seed, args.model),
            "match_blind": match_eval(r, n, bcard, None, args.seed, args.model, variants=(("prose", True),)),
        }

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        res = dict(pool.map(judge, sample))

    def verdicts(key):
        return dict(Counter(x[key]["verdict"] for x in res.values()))

    def rate(key, variant, field, want):
        vals = []
        for x in res.values():
            m = x[key]
            if not m or variant not in m:
                continue
            v = m[variant][field]
            vals += v if isinstance(v, list) else [v]
        return f"{sum(v is want for v in vals)}/{len(vals)}"

    report = {
        "sample": len(sample),
        "blueprint vs summary": verdicts("gold"),
        "blueprint vs blind summary": verdicts("gold_blind"),
        "blueprint of OTHER decl vs summary (control)": verdicts("gold_decoy"),
        "full: real accepted": rate("match", "full", "real", True),
        "full: mutants rejected": rate("match", "full", "mutants", False),
        "full: decoy rejected (control)": rate("match", "full", "decoy", False),
        "prose: real accepted": rate("match", "prose", "real", True),
        "prose: mutants rejected": rate("match", "prose", "mutants", False),
        "prose: decoy rejected (control)": rate("match", "prose", "decoy", False),
        "blind prose: real accepted": rate("match_blind", "prose", "real", True),
        "blind prose: mutants rejected": rate("match_blind", "prose", "mutants", False),
    }
    detail = {
        n: {"blueprint": bp[n], "card": cards[n][0], "blind_card": cards[n][1], **res[n]} for n in sample
    }
    out = args.graph.parent / f"{args.graph.stem}-gold.json"
    out.write_text(json.dumps({"report": report, "detail": detail}, indent=1, ensure_ascii=False))
    print(json.dumps(report, indent=2, ensure_ascii=False))
    for n in sample:
        g = res[n]["gold"]
        if g["verdict"] != "same":
            print(f"  {g['verdict']}: {n}: {g['discrepancies']}")


def run_drift(args) -> None:
    from collections import Counter

    from . import drift
    from .blueprint import parse

    bp = parse(args.blueprint)
    r = audit(load_graph(args.graph))
    out = drift.run(args.project, r, bp, args.model, args.workers, args.controls, args.seed)
    by_kind = Counter((r.nodes[n]["kind"], x["verdict"]) for n, x in out["results"].items())
    report = {
        "tagged declarations": len(out["results"]),
        "verdicts": drift.tally(out["results"]),
        "verdicts by kind": {f"{k}/{v}": c for (k, v), c in sorted(by_kind.items(), key=str)},
        "control: other blueprint (should not be same)": drift.tally(out["decoy"]),
        "control: mutated Lean (should not be same)": drift.tally(out["planted"]),
    }
    path = args.graph.parent / f"{args.graph.stem}-drift.json"
    path.write_text(json.dumps({"report": report, **out}, indent=1, ensure_ascii=False))
    print(json.dumps(report, indent=2))
    for n, x in sorted(out["results"].items()):
        if x["verdict"] not in ("same", None):
            print(f"  {x['verdict']:14} {n}: {x['reason']}")


def run_prune(args) -> None:
    import difflib

    from .prune import prune
    from .verify import module_path

    source = args.source.read_text()
    new, removed, v = prune(args.project, args.module, source, args.keep)
    out = args.source.with_suffix(".pruned.lean")
    out.write_text(new)
    original = module_path(args.project.resolve(), args.module).read_text()
    diff = difflib.unified_diff(original.splitlines(keepends=True), new.splitlines(keepends=True),
                                fromfile=f"a/{args.module}", tofile=f"b/{args.module}")
    out.with_suffix(".diff").write_text("".join(diff))
    print(json.dumps({
        "removed": len(removed),
        "lines": [len(source.splitlines()), len(new.splitlines())],
        "original_lines": len(original.splitlines()),
        "accepted": v.accepted,
        "failed": v.failed(),
    }, indent=2))
    print("removed:", ", ".join(removed))


def run_compress(args) -> None:
    import difflib

    from .compress import Compressor, apply_all
    from .verify import check_module, module_path

    r = audit(load_graph(args.graph))
    stem = args.graph.stem
    outdir = args.graph.parent / f"{stem}-compress"
    outdir.mkdir(parents=True, exist_ok=True)
    comp = Compressor(args.project, r, attempts=args.attempts, model=args.model, log=outdir / "attempts.jsonl")
    names = args.only or comp.targets()
    if args.limit:
        names = names[: args.limit]
    print(f"{len(names)} target(s)", flush=True)
    outcomes = comp.run(names, workers=args.workers)
    accepted = [o for o in outcomes if o.best]
    summary_out = {
        "targets": len(outcomes),
        "accepted": len(accepted),
        "lines_before": sum(o.old_lines for o in accepted),
        "lines_after": sum(o.best.new_lines for o in accepted),
        "per_decl": {o.decl: [o.old_lines, o.best.new_lines, o.best.source] for o in accepted},
        "rejected": sorted(o.decl for o in outcomes if not o.best),
    }
    for mod, src in apply_all(args.project, outcomes).items():
        path = module_path(args.project.resolve(), mod)
        (outdir / f"{mod}.lean").write_text(src)
        diff = difflib.unified_diff(
            path.read_text().splitlines(keepends=True), src.splitlines(keepends=True),
            fromfile=f"a/{mod}", tofile=f"b/{mod}")
        (outdir / f"{mod}.diff").write_text("".join(diff))
        n_mod = sum(1 for o in accepted if o.module == mod)
        print(f"final check of {mod} with all {n_mod} rewrites applied ...", flush=True)
        v = check_module(args.project, mod, src)
        summary_out.setdefault("final_check", {})[mod] = {"accepted": v.accepted, "failed": v.failed()}
    (outdir / "summary.json").write_text(json.dumps(summary_out, indent=2))
    print(json.dumps({k: v for k, v in summary_out.items() if k != "per_decl"}, indent=2))


def run_gui(args) -> None:
    from .gui import bundle

    bp = None
    if args.blueprint:
        from .blueprint import parse
        bp = parse(args.blueprint)
    data = bundle(audit(load_graph(args.graph)), args.graph, args.project and args.project.resolve(), bp, args.root)
    out = Path(__file__).resolve().parent.parent / "web" / "public" / "data" / f"{args.graph.stem}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(data, ensure_ascii=False))
    (out.parent / "index.json").write_text(json.dumps(sorted(p.stem for p in out.parent.glob("*.json") if p.stem != "index")))
    print(f"{len(data['nodes'])} declarations -> {out} ({out.stat().st_size // 1024} KB)")


def run_export_audit(args) -> None:
    from .bigexport import analyse

    cfg = json.loads(args.comparator.read_text())
    out = analyse(args.graph, args.mathlib_names, cfg["theorem_names"], cfg["permitted_axioms"])
    args.out.write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print(json.dumps({k: v for k, v in out.items() if not k.startswith(("largest", "most used"))}, indent=1)[:6000])


def run_usage(args) -> None:
    import time

    from .llm import MAX_UTIL, usage

    for account, info in usage().items():
        print(f"{account}: status {info.get('status')}, pause threshold {MAX_UTIL:.0%}")
        for name, w in (info.get("unifiedWindows") or {}).items():
            reset = time.strftime("%a %H:%M", time.localtime(w.get("resetsAt", 0)))
            print(f"  {name:10} {w.get('utilization', 0):.0%} used, resets {reset}")


def run_story(args) -> None:
    from .audit import line_count
    from .gui import ROUTINE_BLAST, ROUTINE_LINES, default_root
    from .story import key_steps, write_story

    r = audit(load_graph(args.graph))
    root = args.root or default_root(r)
    routine = lambda n: line_count(r.nodes[n]) < ROUTINE_LINES and r.blast[n] <= ROUTINE_BLAST
    if args.dry_run:
        print(root, "<-", key_steps(r, root, args.steps, routine))
        return
    cards = json.loads(summaries_path(args.graph).read_text())
    story = write_story(r, root, cards, args.steps, args.model, routine)
    path = args.graph.parent / f"{args.graph.stem}-story.json"
    path.write_text(json.dumps(story, indent=1, ensure_ascii=False))
    print(json.dumps(story, indent=1, ensure_ascii=False))


def run_prune_project(args) -> None:
    import difflib

    from .prune import prune_project

    sources = {p.stem: p.read_text() for p in args.sources.glob(f"{args.prefix}*.lean")}
    res = prune_project(args.project, args.prefix, sources, args.keep, log=lambda m: print(m, flush=True))
    args.out.mkdir(parents=True, exist_ok=True)
    before = after = 0
    for mod, src in res["sources"].items():
        orig = res["original"][mod]
        before += len(orig.splitlines())
        after += len(src.splitlines())
        if src != orig:
            (args.out / f"{mod}.lean").write_text(src)
            diff = difflib.unified_diff(orig.splitlines(keepends=True), src.splitlines(keepends=True),
                                        fromfile=f"a/{mod}", tofile=f"b/{mod}")
            (args.out / f"{mod}.diff").write_text("".join(diff))
    summary = {k: v for k, v in res.items() if k not in ("sources", "original")}
    summary["lines"] = [before, after]
    (args.out / "summary.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k not in ("deleted", "merged")}, indent=1))
    print(f"deleted {len(res['deleted'])}, merged {len(res['merged'])}")


def run_shrink(args) -> None:
    from concurrent.futures import ThreadPoolExecutor, as_completed

    from .audit import line_count
    from .shrink import shrink

    r = audit(load_graph(args.graph))
    names = args.only or sorted(
        (n for n, d in r.nodes.items() if d["kind"] == "theorem" and d["start_line"]
         and line_count(d) >= args.min_lines), key=lambda n: -line_count(r.nodes[n]))
    outdir = args.graph.parent / f"{args.graph.stem}-shrink"
    outdir.mkdir(parents=True, exist_ok=True)
    log = (outdir / "results.jsonl").open("a")
    done = {json.loads(l)["name"] for l in (outdir / "results.jsonl").read_text().splitlines()}
    todo = [n for n in names if n not in done]
    print(f"{len(todo)} theorem(s) to try ({len(done)} done before)", flush=True)

    def one(n):
        d = r.nodes[n]
        return shrink(args.project, d["module"], n, d["start_line"], d["end_line"])

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futs = {pool.submit(one, n): n for n in todo}
        for f in as_completed(futs):
            try:
                s = f.result()
            except Exception as e:  # keep going; record the failure
                print(f"  {futs[f]}: error {e}", flush=True)
                continue
            row = {"name": s.name, "old_lines": s.old_lines, "new_lines": s.new_lines, "removed": s.removed,
                   "tries": s.tries, "note": s.note, "accepted": bool(s.verdict and s.verdict.accepted),
                   "failed": s.verdict.failed() if s.verdict else None,
                   "text": s.text if s.verdict and s.verdict.accepted else None}
            log.write(json.dumps(row) + "\n")
            log.flush()
            print(f"  {s.name}: {s.old_lines} -> {s.new_lines} ({s.removed} steps, {s.tries} tries)"
                  f"{' ACCEPTED' if row['accepted'] else ''} {s.note}", flush=True)
    rows = [json.loads(l) for l in (outdir / "results.jsonl").read_text().splitlines()]
    acc = [x for x in rows if x["accepted"]]
    summary = {"tried": len(rows), "shrunk": len(acc), "lines_before": sum(x["old_lines"] for x in acc),
               "lines_after": sum(x["new_lines"] for x in acc), "steps_removed": sum(x["removed"] for x in acc),
               "notes": dict(__import__("collections").Counter(x["note"] for x in rows if x["note"]))}
    (outdir / "summary.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps(summary, indent=1))


def run_cluster(args) -> None:
    from .cluster import clusters

    cards = json.loads(summaries_path(args.graph).read_text())
    out = clusters(audit(load_graph(args.graph)), cards, args.min_size, args.model)
    path = args.graph.parent / f"{args.graph.stem}-clusters.json"
    path.write_text(json.dumps(out, indent=1, ensure_ascii=False))
    for c in out["clusters"]:
        print(f"{c['size']:5}  {c['title']}: {c['summary']}")


def run_lens(args) -> None:
    from .gui import default_root
    from .lens import lens

    concepts = json.loads((Path(__file__).resolve().parent.parent / "concepts.json").read_text())
    r = audit(load_graph(args.graph))
    cards = json.loads(summaries_path(args.graph).read_text()) if summaries_path(args.graph).exists() else {}
    out = lens(r, cards, concepts[args.concept], args.root or default_root(r), args.sample, args.model)
    path = args.graph.parent / f"{args.graph.stem}-lens-{args.concept}.json"
    path.write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print(json.dumps({k: v for k, v in out.items() if k != "members"}, indent=1))
