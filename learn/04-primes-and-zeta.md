# Primes and the zeta function: a map of the Strong PNT proof

Source: `~/prooflens-targets/strongpnt`. About 28k lines, mostly written by
Math Inc's Gauss agent from a human blueprint (`blueprint/src/PNT/*.tex`). The project's README says "Humans provided the high-level blueprint" and that the blueprint was "used by the autoformalizer". Its public history is a single commit, so the order in which blueprint and code were written cannot be checked from the repository.

## 1. Counting primes

π(x) is the number of primes up to x. π(10) = 4, π(100) = 25,
π(1,000,000) = 78,498.

**Prime Number Theorem (1896, Hadamard and de la Vallée Poussin):**
π(x) is approximately x / log x, in the sense that the ratio tends to 1.
Equivalently: near a large number N, about 1 in log N numbers is prime.

## 2. A better way to count: Chebyshev's ψ

Counting primes with weight 1 is awkward. Analysts count with weight log p,
and include prime powers:

  ψ(x) = sum of log p over all prime powers pᵏ ≤ x.

The function that gives log p at pᵏ and 0 elsewhere is called Λ (von
Mangoldt), so ψ(x) = Σ_{n ≤ x} Λ(n). The PNT is equivalent to **ψ(x) ≈ x**.

## 3. The bridge: Euler's product

The zeta function is ζ(s) = 1 + 1/2ˢ + 1/3ˢ + … for s > 1. Euler showed

  ζ(s) = product over primes p of 1 / (1 − p⁻ˢ).

(Expand each factor as 1 + p⁻ˢ + p⁻²ˢ + … and multiply out; every whole
number appears once because factorisation into primes is unique.)

This identity puts the whole numbers on one side and the primes on the other.
It is the reason a function of s can know about primes.

## 4. Why "log derivative"

Take the logarithm of Euler's product and differentiate. You get

  −ζ′(s)/ζ(s) = Σ Λ(n) / nˢ.

The coefficients are exactly the Λ(n) that ψ adds up. So information about
−ζ′/ζ becomes information about ψ. This is why the blueprint has a chapter
called *Log Derivative*.

## 5. Zeros control the error

Let s be a complex number, s = σ + it. ζ extends to all complex s except
s = 1, where it has a pole. −ζ′/ζ has a pole wherever ζ has a zero.

There is an exact formula (the *explicit formula*), roughly:

  ψ(x) = x − Σ over zeros ρ of ζ of x^ρ / ρ − (small terms).

The main term x comes from the pole at s = 1. Each zero ρ = β + iγ contributes
a wave of size about x^β. A zero with β close to 1 would make an error almost
as large as x itself. **The PNT is the statement that no zero has β = 1.**
Better error terms need zeros kept further from the line σ = 1.

## 6. What the Strong PNT proves

```lean
theorem Strong_PNT : ∃ c > 0,
    (ψ - id) =O[atTop] fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))
```

In words: ψ(x) = x + an error at most a constant times x·e^(−c√(log x)).
The error is smaller than x / (log x)ᵏ for every k.

This comes from the **zero-free region** (de la Vallée Poussin): ζ has no
zeros with σ > 1 − c / log|t|. The strip gets thinner as t grows, which is why
the error is only e^(−c√log x) and not a power of x.

For comparison, **RH** says every zero (apart from the "trivial" ones at
−2, −4, …) has β = 1/2. That gives ψ(x) = x + O(√x · (log x)²).

## 7. The proof's chapters

| File | Blueprint chapter | Role, in plain English |
|---|---|---|
| `PNT1_ComplexAnalysis` | Complex Analysis: Borel–Carathéodory I and II, integral antiderivative, complex log | General tools. Borel–Carathéodory turns a bound on the real part of an analytic function into a bound on the whole function. |
| `PNT2_LogDerivative` | Log Derivative | Bounds f′/f for an analytic function f in terms of its nearby zeros. Applied later with f = ζ. |
| `PNT3_RiemannZeta` | Riemann Zeta Function: lower bound, upper bound, derivatives | Concrete estimates on ζ and ζ′ near σ = 1. |
| `PNT4_ZeroFreeRegion` | Zero Free Region; bound on ζ′/ζ | The key step: no zeros in the thin strip, and a bound on ζ′/ζ there. Uses the inequality 3 + 4cos θ + cos 2θ ≥ 0. |
| `PNT5_Strong` | Strong PNT | Recovers ψ from −ζ′/ζ with a smoothed contour integral (`SmoothedChebyshevClose`, `MellinOfSmooth1cExplicit`), moves the contour into the zero-free region, and adds up the error terms. |
| `ZetaZeroFree`, `Z0` | adapted from PrimeNumberTheoremAnd | Supporting results reused from the human-led PNT+ project. |

The trick in PNT4, in one line: for σ > 1,
ζ(σ)³ · |ζ(σ+it)|⁴ · |ζ(σ+2it)| ≥ 1, from 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0.
If ζ had a zero at 1 + it, the middle factor would vanish to 4th order while ζ(σ)³
blows up only to 3rd order, and the product would go to 0. Contradiction.

## Exercises

1. Compute ψ(10) by hand. (Prime powers up to 10: 2, 3, 4, 5, 7, 8, 9.)
2. Check 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² using cos 2θ = 2cos²θ − 1.
3. Open `PNT4_ZeroFreeRegion.lean` and find where that inequality is used.
