# Learning notes

Plain-English notes written alongside the code. They are a study guide, not a
textbook. Where a note explains how a Lean proof works, it was reconstructed
from the Lean code by hand or by a model. Treat it as a reading of the code
and check it against the code.

## Reading order

1. [01-the-map.md](01-the-map.md): what Lean is, why a proof is a graph, and how the three targets connect.
2. [02-erdos-1051.md](02-erdos-1051.md): the first target. One idea, the same one behind "e is irrational".
3. [03-graph-algorithms.md](03-graph-algorithms.md): the algorithms in `theoremmap/graph.py`, and the interview problems they match.
4. [04-primes-and-zeta.md](04-primes-and-zeta.md): the Prime Number Theorem, the zeta function, and the chapters of the Strong PNT proof.
5. [05-riemann-hypothesis.md](05-riemann-hypothesis.md): the final boss. What was claimed, what is checked, what is disputed.
6. [06-checking-a-rewrite.md](06-checking-a-rewrite.md): why "it compiles" is not enough, and the seven checks a shortened proof must pass.
7. [07-testing-the-explanations.md](07-testing-the-explanations.md): how the AI summaries are tested for invented content, with controls.
8. [08-what-compression-found.md](08-what-compression-found.md): how much shorter the proofs got, and why deleting steps is not enough.

## Reading list, easiest first

Number theory:
- Barry Mazur and William Stein, *Prime Numbers and the Riemann Hypothesis* (Cambridge, 2016). Short, pictures on every page, little algebra. A free draft is online. Start here.
- John Derbyshire, *Prime Obsession* (2003). Popular history of RH. Alternates story chapters with maths chapters.
- 3Blue1Brown, "Visualizing the Riemann zeta function and analytic continuation" (YouTube).
- Don Zagier, "Newman's Short Proof of the Prime Number Theorem", *American Mathematical Monthly* 104 (1997). Four pages. The shortest complete proof of PNT. Needs basic complex analysis.
- Tom Apostol, *Introduction to Analytic Number Theory* (Springer). Chapters 1–4 (arithmetic functions, Chebyshev), then 11–13 (Dirichlet series, zeta, PNT). The standard first course.
- Harold Davenport, *Multiplicative Number Theory*. Chapter 13 (zero-free region) and 17–18 (explicit formula, PNT with error term). This is the mathematics of the Strong PNT target.

Lean:
- Kevin Buzzard's *Natural Number Game* (online). An hour or two; teaches what a tactic is.
- *Mathematics in Lean* (free, leanprover-community). Read chapters 1–3 to follow the Erdős proof.

Complex analysis (needed for PNT and RH):
- Tristan Needham, *Visual Complex Analysis*. Pictures first.
- Elias Stein and Rami Shakarchi, *Complex Analysis*. Chapters 1–3 and 6 (zeta and PNT).
9. [09-prior-work.md](09-prior-work.md): what Lean Census and others already measure, and what is left to TheoremMap.
10. [10-matched-pairs.md](10-matched-pairs.md): the same IMO and Putnam problems proved by different AI systems and by people.
