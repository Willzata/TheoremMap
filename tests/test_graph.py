import random

import pytest

from theoremmap.graph import Graph


def diamond():
    # main uses a and b; a and b both use base.
    return Graph(["main", "a", "b", "base"], {"main": {"a", "b"}, "a": {"base"}, "b": {"base"}})


def test_topo_order_puts_dependencies_first():
    order = diamond().topo_order()
    assert order.index("base") < order.index("a") < order.index("main")
    assert order.index("base") < order.index("b") < order.index("main")


def test_blast_radius_counts_each_dependent_once():
    assert diamond().blast_radius() == {"main": 0, "a": 1, "b": 1, "base": 3}


def test_depth():
    assert diamond().depth() == {"base": 0, "a": 1, "b": 1, "main": 2}


def test_cycle_detected():
    g = Graph(["x", "y", "z"], {"x": {"y"}, "y": {"z"}, "z": {"x"}})
    with pytest.raises(ValueError):
        g.topo_order()
    comps = g.strongly_connected_components()
    assert sorted(map(sorted, comps)) == [["x", "y", "z"]]


def test_tarjan_mixed():
    # a<->b cycle, c alone, d->c
    g = Graph(list("abcd"), {"a": {"b"}, "b": {"a", "c"}, "d": {"c"}})
    comps = sorted(sorted(c) for c in g.strongly_connected_components())
    assert comps == [["a", "b"], ["c"], ["d"]]


def test_tarjan_deep_chain_no_recursion_limit():
    n = 5000
    names = [f"n{i}" for i in range(n)]
    g = Graph(names, {names[i]: {names[i + 1]} for i in range(n - 1)})
    assert len(g.strongly_connected_components()) == n


@pytest.mark.parametrize("seed", range(20))
def test_bitset_blast_radius_matches_bfs(seed):
    rng = random.Random(seed)
    n = 60
    names = [f"d{i}" for i in range(n)]
    # Random DAG: node i may only use nodes with larger index.
    edges = {names[i]: {names[j] for j in range(i + 1, n) if rng.random() < 0.08} for i in range(n)}
    g = Graph(names, edges)
    fast = g.blast_radius()
    for v in names:
        assert fast[v] == len(g.downstream(v))


def test_communities_split_two_cliques():
    a = [f"a{i}" for i in range(5)]
    b = [f"b{i}" for i in range(5)]
    edges = {u: {v for v in grp if v < u} for grp in (a, b) for u in grp}
    edges["b0"] = {"a0"}  # one bridge
    c = Graph(a + b, edges).communities()
    assert len({c[x] for x in a}) == 1 and len({c[x] for x in b}) == 1
    assert c["a0"] != c["b0"]


def test_nmi():
    from theoremmap.cluster import nmi

    assert abs(nmi([0, 0, 1, 1], ["x", "x", "y", "y"]) - 1) < 1e-9
    assert abs(nmi([0, 1, 0, 1], [0, 0, 1, 1])) < 1e-9
