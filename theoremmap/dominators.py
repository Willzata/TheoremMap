"""Where the work is: the dominator tree of a proof.

Result X dominates result Y if every chain of uses from the main theorem
down to Y passes through X. The immediate dominators form a tree. The
subtree under X is the part of the proof that hangs on X alone, so its
weight (total proof size inside it) says how much of the argument X
carries. Wrappers and data bundles carry little weight and drop out; the
chain of heavy dominators from the root is the spine of the argument.

Algorithm: Cooper, Harvey and Kennedy, "A Simple, Fast Dominance
Algorithm" (iterative, on reverse postorder), on integer arrays so it runs
on the 1.5M-declaration RH export. Several main theorems are joined under
one virtual root.
"""

from __future__ import annotations

from array import array


def dominators(n: int, succ, roots: list[int]):
    """Immediate dominators for nodes reachable from `roots`.

    `succ(i)` lists what node i uses. Returns (idom, order): idom[i] is the
    immediate dominator (-1 if unreachable, `n` for the virtual root), and
    order is the reachable nodes in reverse postorder.
    """
    VR = n  # virtual root
    post = array("i", [-1]) * (n + 1)
    order: list[int] = []
    seen = bytearray(n + 1)
    # iterative DFS for postorder
    stack = [(VR, iter(roots))]
    seen[VR] = 1
    while stack:
        v, it = stack[-1]
        for w in it:
            if not seen[w]:
                seen[w] = 1
                stack.append((w, iter(succ(w))))
                break
        else:
            stack.pop()
            post[v] = len(order)
            order.append(v)
    order.reverse()  # reverse postorder, VR first
    preds: dict[int, list[int]] = {}
    for v in order:
        for w in (roots if v == VR else succ(v)):
            preds.setdefault(w, []).append(v)
    idom = array("i", [-1]) * (n + 1)
    idom[VR] = VR

    def intersect(a: int, b: int) -> int:
        while a != b:
            while post[a] < post[b]:
                a = idom[a]
            while post[b] < post[a]:
                b = idom[b]
        return a

    changed = True
    while changed:
        changed = False
        for v in order[1:]:
            new = -1
            for p in preds.get(v, ()):
                if idom[p] != -1:
                    new = p if new == -1 else intersect(p, new)
            if new != -1 and idom[v] != new:
                idom[v] = new
                changed = True
    return idom, order


def subtree_weights(idom, order, weight) -> array:
    """Total weight of each node's dominator subtree (itself included)."""
    n = len(idom) - 1
    tot = array("d", [0.0]) * (n + 1)
    for v in reversed(order):  # children before parents
        if v != n:
            tot[v] += weight(v)
            p = idom[v]
            if p != -1:
                tot[p] += tot[v]
    return tot
