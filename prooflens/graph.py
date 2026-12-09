"""Dependency-graph algorithms, written out by hand.

Convention: an edge u -> v means "u uses v". So following edges goes *down*
towards the basic lemmas, and following them backwards goes *up* towards the
main theorem.

  - upstream of u   = everything u relies on   (follow edges forwards)
  - downstream of v = everything that breaks if v is wrong (follow backwards)

See learn/03-graph-algorithms.md for a plain-English walk-through.
"""

from __future__ import annotations

from collections import deque


class Graph:
    def __init__(self, nodes: list[str], edges: dict[str, set[str]]):
        self.nodes = list(nodes)
        known = set(self.nodes)
        # deps[u] = what u uses. users[v] = what uses v.
        self.deps: dict[str, set[str]] = {n: set() for n in self.nodes}
        self.users: dict[str, set[str]] = {n: set() for n in self.nodes}
        for u, vs in edges.items():
            for v in vs:
                if u in known and v in known and u != v:
                    self.deps[u].add(v)
                    self.users[v].add(u)

    # ------------------------------------------------------------------
    def topo_order(self) -> list[str]:
        """Kahn's algorithm. Returns nodes with dependencies before users.

        Count, for each node, how many of its dependencies are not yet placed.
        Nodes with count 0 can go next. Placing a node lowers the count of
        every node that uses it. If some nodes never reach 0 there is a cycle.
        """
        remaining = {n: len(self.deps[n]) for n in self.nodes}
        ready = deque(sorted(n for n, k in remaining.items() if k == 0))
        order: list[str] = []
        while ready:
            v = ready.popleft()
            order.append(v)
            for u in sorted(self.users[v]):
                remaining[u] -= 1
                if remaining[u] == 0:
                    ready.append(u)
        if len(order) != len(self.nodes):
            raise ValueError("graph has a cycle; run strongly_connected_components()")
        return order

    # ------------------------------------------------------------------
    def strongly_connected_components(self) -> list[list[str]]:
        """Tarjan's algorithm, iterative (Python's recursion limit is ~1000).

        A strongly connected component is a set of nodes that can all reach
        each other. In a Lean environment every component should have size 1,
        because Lean only lets a declaration use earlier declarations. A
        larger component means the extraction is wrong.

        Each node gets `index` (when DFS first saw it) and `low` (the smallest
        index reachable from its DFS subtree through at most one back edge).
        When low == index, the node is the root of a component, and the
        component is everything above it on the stack.
        """
        index: dict[str, int] = {}
        low: dict[str, int] = {}
        on_stack: set[str] = set()
        stack: list[str] = []
        components: list[list[str]] = []
        counter = 0

        for root in self.nodes:
            if root in index:
                continue
            # Each frame: (node, iterator over its deps).
            work = [(root, iter(sorted(self.deps[root])))]
            index[root] = low[root] = counter
            counter += 1
            stack.append(root)
            on_stack.add(root)
            while work:
                v, it = work[-1]
                pushed = False
                for w in it:
                    if w not in index:
                        index[w] = low[w] = counter
                        counter += 1
                        stack.append(w)
                        on_stack.add(w)
                        work.append((w, iter(sorted(self.deps[w]))))
                        pushed = True
                        break
                    if w in on_stack:
                        low[v] = min(low[v], index[w])
                if pushed:
                    continue
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.discard(w)
                        comp.append(w)
                        if w == v:
                            break
                    components.append(comp)
        return components

    # ------------------------------------------------------------------
    def downstream_sets(self) -> dict[str, int]:
        """For every node, the set of nodes that depend on it, as a bitset.

        Dynamic programming over the topological order, users first:
            down[v] = union over u in users[v] of ({u} | down[u])
        Python ints are arbitrary-size, so bit i stands for node i and set
        union is `|`. One pass computes all sets in O(V + E) big-int ops.
        """
        order = self.topo_order()
        bit = {n: 1 << i for i, n in enumerate(order)}
        down: dict[str, int] = {}
        for v in reversed(order):
            acc = 0
            for u in self.users[v]:
                acc |= bit[u] | down[u]
            down[v] = acc
        return down

    def blast_radius(self) -> dict[str, int]:
        """Number of declarations that (transitively) depend on each node."""
        return {n: s.bit_count() for n, s in self.downstream_sets().items()}

    def depth(self) -> dict[str, int]:
        """Length of the longest chain of dependencies below each node.

        Longest path is hard in general graphs but easy in a DAG:
            depth[u] = 0 if u uses nothing, else 1 + max(depth[v] for v in deps[u])
        computed in topological order so every depth[v] is ready when needed.
        """
        d: dict[str, int] = {}
        for u in self.topo_order():
            d[u] = 1 + max((d[v] for v in self.deps[u]), default=-1)
        return d

    def upstream(self, node: str) -> set[str]:
        """Everything `node` relies on (breadth-first search along deps)."""
        return self._reach(node, self.deps)

    def downstream(self, node: str) -> set[str]:
        """Everything that relies on `node` (BFS along users)."""
        return self._reach(node, self.users)

    @staticmethod
    def _reach(start: str, adj: dict[str, set[str]]) -> set[str]:
        seen = {start}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
        seen.discard(start)
        return seen
