from theoremmap.dominators import dominators, subtree_weights


def test_diamond_and_chain():
    # 0 uses 1 and 2; both use 3; 3 uses 4.  Only 0 and 3 dominate 4.
    succ = {0: [1, 2], 1: [3], 2: [3], 3: [4], 4: []}
    idom, order = dominators(5, lambda i: succ[i], [0])
    assert idom[0] == 5 and idom[1] == 0 and idom[2] == 0 and idom[3] == 0 and idom[4] == 3
    w = subtree_weights(idom, order, lambda i: 1.0)
    assert w[3] == 2 and w[0] == 5
