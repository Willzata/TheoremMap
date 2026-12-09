# Graph algorithms in TheoremMap

All of these are in `theoremmap/graph.py`, written without a graph library.
Tests are in `tests/test_graph.py`.

Convention: an edge u → v means "u uses v".

## Topological sort (Kahn's algorithm)

**Problem:** order the declarations so every declaration comes after
everything it uses. This is the order Stage 3 summarises in.

**Idea:** count each node's unplaced dependencies. A node with count 0 can go
next. Placing it lowers the count of every node that uses it. If nodes are
left over at the end, there is a cycle.

**Cost:** O(V + E): each node and edge is touched once.

**Practice:** LeetCode 207 *Course Schedule* (is there a cycle?) and 210
*Course Schedule II* (return the order). Same algorithm.

## Strongly connected components (Tarjan)

**Problem:** find groups of nodes that can all reach each other. In a Lean
environment there should be none bigger than one node, so TheoremMap uses this
as a check that the extractor is right.

**Idea:** depth-first search. Give each node a number when first visited
(`index`) and track the smallest number reachable from below it (`low`). A
node whose `low` equals its `index` is the root of a component; pop the stack
down to it.

**Why iterative:** Python stops recursion at about 1000 levels. The RH proof
has import chains 203 modules deep and declaration chains far deeper.
`test_tarjan_deep_chain_no_recursion_limit` checks a 5000-node chain.

**Practice:** LeetCode 1192 *Critical Connections in a Network* uses the same
`low`-link idea to find bridges.

**Where it actually mattered.** The extractor needs the axioms behind every
declaration. Lean's `collectAxioms` walks all of Mathlib again for each one:
475 of the 482 seconds on Strong PNT. Caching the answer per constant (DP over
the graph) should fix that, but the full constant graph is *not* acyclic: an
inductive type lists its constructors, and each constructor's type mentions
the inductive. A memoised DFS looped forever on the first fixture. The
textbook fix is to run Tarjan, treat each component as one node (everything in
a cycle reaches everything else, so they share one answer), and do the DP on
that acyclic "condensation". `axiomsMemo` in `extractor/Extract.lean` does
exactly this. Result: 26 seconds, identical output.

## Reachability (BFS)

**Problem:** everything a declaration relies on (upstream), or everything that
relies on it (downstream). This is the hover highlight in the GUI.

**Idea:** breadth-first search from the node with a queue and a seen-set.

**Practice:** LeetCode 200 *Number of Islands*, 133 *Clone Graph*.

## Blast radius for every node (DP with bitsets)

**Problem:** for *every* declaration, how many declarations depend on it.

BFS from each node costs O(V · (V + E)). Instead, use dynamic programming in
topological order, users first:

    down[v] = union over u that use v of ({u} ∪ down[u])

Sets are stored as Python integers used as bitsets (bit i = node i), so union
is `|` and size is `bit_count()`. A test checks it against BFS on random DAGs.

Plain "count the users" does not work: in a diamond (main uses a and b; both
use base) base has two paths up to main, and main must be counted once. Sets
handle that; counting does not.

**Practice:** LeetCode 329 *Longest Increasing Path in a Matrix* (DP over a
DAG), 338 *Counting Bits* (bit tricks).

**Limit:** each bitset has V bits. For Erdős (113) or Strong PNT (~1.1k) this is
nothing. For RH (~1.06M declarations) it would be up to 10¹² bits. Options for
later: exact BFS only for the nodes a user looks at, or an approximate count
using a sketch (HyperLogLog / min-hash). Choosing one is a good exercise.

## Depth (longest path in a DAG)

**Problem:** the longest chain of dependencies below a declaration. A rough
measure of how many layers of argument it rests on.

Longest path is NP-hard in a general graph but linear in a DAG:

    depth[u] = 1 + max(depth[v] for v that u uses), or 0 if u uses nothing

computed in topological order.

## A note on "shortest-path blast radius"

Shortest paths answer "how far is A from B". Blast radius asks "how many
nodes can reach B", which is a reachability count. Shortest paths become
useful for a different question: "show me the shortest chain of lemmas from
this helper up to the main theorem", which the GUI can use to explain why a
lemma matters. BFS gives it directly, because the edges have no weights.

## Parallel topological order (summaries)

Stage 3 summarises a declaration only after everything it uses. That is
Kahn's algorithm with a twist: instead of taking one ready node at a time,
hand every ready node to a pool of workers. When a worker finishes, lower the
count of each user; any that reach 0 join the ready list. See
`Summarizer.run` in `theoremmap/summarize.py`.

## Parallel Lean checks

Stage 2 runs many `lake env lean` checks. That is a worker pool: a fixed
number of workers, a queue of jobs, results gathered as they finish
(`Compressor.run`, `ThreadPoolExecutor` + `as_completed`). Threads are enough
because the heavy work happens in separate Lean processes; the limit is memory
(each check loads Mathlib), not Python.

## Finding topics: Louvain community detection

`Graph.communities` groups declarations so that most dependency edges fall
inside a group and few cross between groups. The score is *modularity*: the
fraction of edges inside groups, minus the fraction you would expect if the
same nodes were wired at random with the same number of edges each.

The Louvain method raises modularity in two alternating phases:

1. **Local moves.** Start with every node in its own group. Visit each node
   and move it into the neighbouring group that raises modularity most. The
   gain only needs three numbers (edges from the node into the group, the
   node's degree, the group's total degree), so each move is cheap. Repeat
   until no move helps.
2. **Aggregation.** Shrink each group to a single node, summing edge
   weights, and run phase 1 again on the smaller graph.

It stops when phase 1 moves nothing. Interview relatives: union-find and
connected components (grouping), and greedy local search.

### Does it find real structure? Measuring against the human blueprint

The Strong PNT blueprint, written by people, splits the proof into 4 chapters
and 15 sections. Louvain never sees those labels, only the dependency edges.
Agreement is measured with *normalised mutual information* (NMI): how much
knowing a declaration's topic tells you about its chapter. NMI is 0 for
unrelated labelings and 1 for identical ones. The control shuffles the topic
labels at random and recomputes NMI 200 times.

| Compared with | NMI | Shuffled control (mean) |
|---|---|---|
| Chapters | 0.51 | 0.03 |
| Sections | 0.71 | 0.09 |

84% of each topic's members sit in that topic's main chapter. The topics
that span chapters are shared tools; "Cauchy formula for circle derivatives"
is used in three of them. So the graph alone recovers most of the authors'
own organisation, at about the level of sections, and the places where it
disagrees are informative rather than noise.
