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

    # ------------------------------------------------------------------
    def communities(self, resolution: float = 1.0) -> dict[str, int]:
        """Louvain method: group nodes into clusters with many edges inside
        and few between. Edges are treated as undirected.

        Quality is *modularity*: the fraction of edges inside clusters minus
        what a random graph with the same degrees would have there. Raising it
        is done in two alternating phases:

        1. Local moves. Visit each node and move it to the neighbouring
           cluster that raises modularity most; repeat until no move helps.
           The gain of moving node i into cluster C only needs k_i,in (edge
           weight from i into C), k_i (i's degree) and Σ_tot(C):
               gain = k_i,in − resolution · Σ_tot(C) · k_i / (2m)
        2. Aggregation. Shrink every cluster to a single node (edge weights
           summed, edges inside a cluster become a self-loop) and go back
           to phase 1 on the smaller graph.

        Stops when phase 1 moves nothing. Returns node -> cluster number.
        """
        # Weighted undirected adjacency on integer ids.
        idx = {n: i for i, n in enumerate(self.nodes)}
        adj: list[dict[int, float]] = [{} for _ in self.nodes]
        for u in self.nodes:
            for v in self.deps[u]:
                a, b = idx[u], idx[v]
                adj[a][b] = adj[a].get(b, 0) + 1
                adj[b][a] = adj[b].get(a, 0) + 1
        member = list(range(len(self.nodes)))  # original node -> current super-node
        while True:
            n = len(adj)
            deg = [sum(w for w in nb.values()) for nb in adj]  # self-loops count twice below
            two_m = sum(deg) or 1.0
            comm = list(range(n))
            tot = deg[:]
            moved_any = False
            improved = True
            while improved:
                improved = False
                for i in range(n):
                    ci = comm[i]
                    links: dict[int, float] = {}
                    for j, w in adj[i].items():
                        if j != i:
                            links[comm[j]] = links.get(comm[j], 0) + w
                    tot[ci] -= deg[i]
                    best, best_gain = ci, links.get(ci, 0) - resolution * tot[ci] * deg[i] / two_m
                    for c, k_in in links.items():
                        gain = k_in - resolution * tot[c] * deg[i] / two_m
                        if gain > best_gain + 1e-12:
                            best, best_gain = c, gain
                    tot[best] += deg[i]
                    if best != ci:
                        comm[i] = best
                        improved = moved_any = True
            if not moved_any:
                break
            # Renumber clusters 0..k-1 and build the aggregated graph.
            renum = {c: k for k, c in enumerate(sorted(set(comm)))}
            member = [renum[comm[m]] for m in member]
            new_adj: list[dict[int, float]] = [{} for _ in renum]
            for i, nb in enumerate(adj):
                for j, w in nb.items():
                    a, b = renum[comm[i]], renum[comm[j]]
                    new_adj[a][b] = new_adj[a].get(b, 0) + w
            adj = new_adj
        return {node: member[i] for i, node in enumerate(self.nodes)}
