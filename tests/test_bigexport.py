"""Whole-environment audit on a tiny hand-made export graph."""

import json

from theoremmap.bigexport import analyse


def rec(name, kind="theorem", deps=(), trivial=False):
    return {"name": name, "kind": kind, "type_deps": [], "value_deps": list(deps), "type_size": 1,
            "value_size": 1, "safety": "safe", "trivial_prop": trivial, "false_hypothesis": False}


def test_targets_axioms_and_unused(tmp_path):
    rows = [
        rec("propext", "axiom"), rec("sorryAx", "axiom"),
        rec("Lib.fact", deps=["propext"]),
        rec("main", deps=["helper", "Lib.fact"]),
        rec("helper", deps=["Lib.fact"]),
        rec("dead", deps=["sorryAx"]),
        rec("Fake", "def", trivial=True),
    ]
    g = tmp_path / "g.jsonl"
    g.write_text("\n".join(json.dumps(r) for r in rows))
    lib = tmp_path / "lib.txt"
    lib.write_text("propext\nsorryAx\nLib.fact\n")
    out = analyse(g, lib, ["main"], ["propext"])
    t = out["targets"]["main"]
    assert t["axioms"] == ["propext"] and t["only permitted axioms"]
    assert t["uses (project)"] == 2  # main, helper
    assert out["project declarations no target uses"]["count"] == 2  # dead, Fake
    f = out["flags (project)"]
    assert f["reaches a non-permitted axiom (incl. sorryAx)"]["examples"] == ["dead"]
    assert f["reaches a non-permitted axiom (incl. sorryAx)"]["in a target's spine"] == 0
    assert f["trivial_prop (def whose value is True)"]["examples"] == ["Fake"]
