# Legendre's three-square theorem in Lean 4

A complete, machine-checked proof in Lean 4 with Mathlib that a natural number is a sum of three squares if and only if it is not of the form 4ᵃ(8k + 7):

```lean
theorem Nat.sum_three_squares_iff {n : ℕ} :
    (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ∀ a k : ℕ, n ≠ 4 ^ a * (8 * k + 7)
```

`#print axioms Nat.sum_three_squares_iff` reports only `propext`, `Classical.choice` and `Quot.sound`: there is no `sorry` and there are no extra axioms.

It also contains **Gauss's Eureka theorem** (1796), that every natural number is a sum of three triangular numbers, as a corollary:

```lean
theorem Nat.sum_three_triangular (n : ℕ) :
    ∃ a b c : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n
```

Why: 8n + 3 is a sum of three squares; a sum of three squares that is 3 mod 8 has all three odd; and (2a + 1)² = 8·(a(a + 1)/2) + 1.

## The proof

It follows Chapter 1 of M. B. Nathanson, *Additive Number Theory: The Classical Bases* (Springer, GTM 164, 1996):

1. A positive definite integral binary form of determinant 1 takes only sums of two squares (Theorem 1.2), by Gauss reduction.
2. A positive definite integral ternary form of determinant 1 takes only sums of three squares (Theorem 1.3). Its least value sits at a primitive vector, which is moved to the first basis vector; completing the square leaves a binary form of determinant m, and its small value forces m = 1.
3. If x² + d = y(dn − 1) with d ≥ 1 and n ≥ 2, the form with matrix (y x 1; x dn−1 0; 1 0 n) has determinant 1 and takes the value n (Lemma 1.7).
4. Dirichlet's theorem on primes in arithmetic progressions and quadratic reciprocity for the Jacobi symbol supply such x, y, d for n ≡ 2 (mod 4) and n ≡ 1, 3, 5 (mod 8) (Lemmas 1.8 and 1.9). Both theorems come from Mathlib.

The three-square theorem is in `ThreeSquares/SumThreeSquares.lean`, about 880 lines; Eureka is in `ThreeSquares/Triangular.lean`. The forms and 3 × 3 matrices are written out coefficient by coefficient, so every identity is a polynomial equation closed by `ring` or `linear_combination`.

## Building

```bash
lake exe cache get
lake build
```

This is pinned to the Mathlib commit in `lakefile.toml`. The toolchain is in `lean-toolchain`.

## Status and reuse

This is not in Mathlib. It was written in Mathlib's style and passes Mathlib's linters, but it is not up to Mathlib's standards for generality. In particular, it does not use Mathlib's `Matrix` and `QuadraticForm` libraries. Anyone is welcome to adapt it, upstream it, or reuse any part of it under the Apache 2.0 licence.

## How it was made

The Lean proof was written by Claude (Anthropic) as an AI agent, following Nathanson's book. The Lean kernel checks every step, so correctness does not depend on trusting the AI.
