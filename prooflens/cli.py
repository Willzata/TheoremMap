"""prooflens command line.

  prooflens extract <lean-project-dir> <ModulePrefix> <out.json>
  prooflens audit <graph.json> [--flagged]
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


def extract(project: Path, prefix: str, out: Path) -> None:
    out = out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PATH=f"{Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    subprocess.run(
        [lake(), "env", "lean", "--run", str(EXTRACTOR), prefix, str(out)],
        cwd=project, env=env, check=True,
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="prooflens")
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
    ev.add_argument("--model", default=None)
    gd = sub.add_parser("gold", help="eval: AI summaries vs a human Lean Blueprint, with controls")
    gd.add_argument("project", type=Path)
    gd.add_argument("graph", type=Path)
    gd.add_argument("blueprint", type=Path, help="directory of blueprint .tex files")
    gd.add_argument("--sample", type=int, default=15)
    gd.add_argument("--seed", type=int, default=0)
    gd.add_argument("--workers", type=int, default=3)
    gd.add_argument("--model", default=None)
    cf = sub.add_parser("counterfeit", help="eval: summaries of famous-named but weaker theorems")
    cf.add_argument("--model", default=None)
    cf.add_argument("--naive", action="store_true", help="ablation: summariser without the 'names can mislead' instruction")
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
    rng = random.Random(args.seed)
    sample = rng.sample(eligible, min(args.sample, len(eligible)))
    decoy = {n: rng.choice([m for m in eligible if m != n]) for n in sample}
    blind = Summarizer(project, r, model=args.model, blind=True)

    def one(n):
        named = match_eval(r, n, cards[n], cards[decoy[n]], args.seed, args.model)
        bcard = blind.summarize(n)
        b = match_eval(r, n, bcard, None, args.seed, args.model, variants=(("prose", True),))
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
    out = args.graph.parent / f"{args.graph.stem}-evals.json"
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
