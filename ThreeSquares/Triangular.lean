/-
Copyright (c) 2026 David Thomas McAll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Thomas McAll
-/
module

public import ThreeSquares.SumThreeSquares

/-!
# Gauss's Eureka theorem

Every natural number is a sum of three triangular numbers `k (k + 1) / 2` (Gauss, 1796:
"ΕΥΡΗΚΑ! num = Δ + Δ + Δ").

The proof: `8 n + 3` is not of the form `4 ^ a * (8 * k + 7)`, so by Legendre's three-square
theorem it is a sum of three squares. Squares are `0`, `1` or `4` modulo `8`, so a sum of three
squares that is `3` modulo `8` has all three terms odd. Finally
`(2 a + 1) ^ 2 = 8 * (a (a + 1) / 2) + 1`.
-/

public section

/-- An odd square minus one is eight times a triangular number. -/
lemma Nat.odd_sq_eq (a : ℕ) : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring

/-- **Gauss's Eureka theorem**: every natural number is a sum of three triangular numbers. -/
theorem Nat.sum_three_triangular (n : ℕ) :
    ∃ a b c : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n := by
  -- `8 n + 3` is a sum of three squares
  have hnot : ∀ a k : ℕ, 8 * n + 3 ≠ 4 ^ a * (8 * k + 7) := by
    intro a k hk
    rcases a with _ | a
    · simp at hk; omega
    · have : 2 ∣ 8 * n + 3 := ⟨2 * 4 ^ a * (8 * k + 7), by rw [hk, pow_succ]; ring⟩
      omega
  obtain ⟨x, y, z, h⟩ := (Nat.sum_three_squares_iff (n := 8 * n + 3)).mpr hnot
  -- all three are odd
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 =
      ((x % 8) ^ 2 % 8 + (y % 8) ^ 2 % 8 + (z % 8) ^ 2 % 8) % 8 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have h3 : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 3 := by omega
  rw [hmod] at h3
  have hx8 := Nat.mod_lt x (by norm_num : 8 > 0)
  have hy8 := Nat.mod_lt y (by norm_num : 8 > 0)
  have hz8 := Nat.mod_lt z (by norm_num : 8 > 0)
  have hodd : x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
    interval_cases hx : x % 8 <;> interval_cases hy : y % 8 <;> interval_cases hz : z % 8 <;> omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = 2 * c + 1 := ⟨z / 2, by omega⟩
  refine ⟨a, b, c, ?_⟩
  rw [Nat.odd_sq_eq, Nat.odd_sq_eq, Nat.odd_sq_eq] at h
  have ha := Nat.even_mul_succ_self a
  have hb := Nat.even_mul_succ_self b
  have hc := Nat.even_mul_succ_self c
  obtain ⟨ra, hra⟩ := ha
  obtain ⟨rb, hrb⟩ := hb
  obtain ⟨rc, hrc⟩ := hc
  rw [hra, hrb, hrc] at h ⊢
  omega
