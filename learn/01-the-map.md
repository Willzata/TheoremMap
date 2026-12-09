# The map

## What Lean is

Lean is a programming language in which a proof is a program and a theorem is
a type. If the program type-checks, the proof is correct. The part that does
the final check is the *kernel*, a small program that people trust because it
is small. Everything else (tactics, automation, AI) only *builds* proof terms;
the kernel checks them.

So "Lean accepted it" means: the statement, exactly as written in Lean,
follows from the axioms. Three things are not covered by that guarantee:

1. **Is the statement the one you meant?** A definition can be subtly wrong. A
   predicate that is always `True` makes a theorem about it empty.
2. **Which axioms were used?** `sorry` (a placeholder) and custom `axiom`s
   are accepted by Lean but prove nothing. `#print axioms` lists them. A normal
   Mathlib proof uses only `propext`, `Classical.choice` and `Quot.sound`.
3. **What does the proof say?** Lean does not explain anything.

TheoremMap Stage 1 answers 2 exactly and part of 1. Stages 3 and 4 try to
answer 3.

## Why a proof is a graph

A Lean project is a list of declarations: definitions (`def`) and theorems
(`theorem`, `lemma`). Each one uses earlier ones. Draw an arrow from A to B
when A uses B, and you get a *directed acyclic graph* (DAG): arrows, no loops,
because Lean only lets you use what was already declared.

- The main theorem sits at the top.
- Basic helper lemmas sit at the bottom.
- The **blast radius** of a lemma is how many declarations sit above it. If
  that lemma were wrong, all of them would lose their proof.

Reading bottom-up (helpers first) is how TheoremMap summarises: when it reaches
a declaration, everything it uses has already been explained.

## The three targets and how they connect

All three are about whole numbers, and two of them are about primes.

**1. Erdős #1051 (2.9k lines).** A sum of fractions built from a fast-growing
sequence of whole numbers is irrational. Elementary: no complex numbers. The
proof is one classic idea (see `02-erdos-1051.md`). Good for learning to read
Lean and for testing compression: the AI proved 8 lemmas twice.

**2. Strong Prime Number Theorem (28k lines).** The primes thin out at a
predictable rate, with an explicit bound on the error. The proof goes through
the Riemann zeta function, a function of a complex variable whose behaviour
encodes the primes (see `04-primes-and-zeta.md`).

**3. Riemann Hypothesis (17.4M lines).** RH says where the zeros of the zeta
function are. If they are where RH says, the error in the Prime Number Theorem
is as small as it can be.

The link between 2 and 3: the Strong PNT proves that zeta has no zeros in a
thin strip next to the line Re(s) = 1, and gets an error term from that. RH
says there are no zeros anywhere to the right of Re(s) = 1/2, which gives a far
smaller error term. Strong PNT is a weak, proven version of what RH would give.
