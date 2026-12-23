/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Primes and smooth numbers

Estimates for sums over primes, from Mertens' theorem, and for the number of integers with
restricted prime factors: a lower bound for the number of `y`-smooth integers in `(x/4, x]` and an
upper bound for the number of integers without small prime factors and with `m` prime factors.
-/

open Finset Filter
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `∑_{p ≤ x} 1/p ≤ C log log x` for `x ≥ 3`. -/
theorem exists_sum_primes_one_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ≤ C * (1 + Real.log (Real.log N)) := by
  sorry

/-- For `0 < δ < 1` and `y` large, `∑_{y^{1-δ} < p ≤ y} 1/p ≥ δ/2`. -/
theorem eventually_le_sum_primes_one_div {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ y : ℝ in atTop,
      δ / 2 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊ with (y ^ (1 - δ) < ((p : ℕ) : ℝ)), 1 / (p : ℝ) := by
  sorry

/-- The `y`-smooth integers in `(x/4, x]`. -/
def smoothWindow (x y : ℝ) : Finset ℕ :=
  {n ∈ Icc 1 ⌊x⌋₊ | x / 4 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y}

/-- **Lower bound for smooth numbers.** Let `1 < z < y`, let `ρ ≤ 1` satisfy
`ρ K ≤ ∑_{z < p ≤ y} 1/p`, where `K ≥ log X / log z`, `K > 0`. Then the number of `y`-smooth
integers in `(x/4, x]` is at least `(x/4) ρ^j`, for `1 ≤ x ≤ X`, `x ≤ y z^j`. -/
theorem le_card_smoothWindow {y z X K ρ : ℝ} (hz : 1 < z) (hzy : z < y) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hK : 0 < K) (hKX : Real.log X ≤ K * Real.log z)
    (hS : ρ * K ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊ with (z < ((p : ℕ) : ℝ)), 1 / (p : ℝ))
    (j : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hxX : x ≤ X) (hx : x ≤ y * z ^ j) :
    x / 4 * ρ ^ j ≤ (smoothWindow x y).card := by
  sorry

/-- **Upper bound for integers without small prime factors.** The number of `l ≤ x` with exactly `m`
prime factors, all of them larger than `w ≥ 2`, is at most `x (2/w)^m exp(w ∑_{p ≤ x} 1/p)`. -/
theorem card_rough_le {w : ℝ} (hw : 2 ≤ w) (N m : ℕ) :
    ((#{l ∈ Icc 1 N | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < (p : ℝ)} : ℕ) : ℝ) ≤
      N * (2 / w) ^ m * Real.exp (w * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
  sorry

/-- The number of integers `k ≤ N` whose prime factors are at most `w` is at most
`(1 + log₂ N)^w`. -/
theorem card_smooth_le (N w : ℕ) :
    #{k ∈ Icc 1 N | ∀ p ∈ k.primeFactors, p ≤ w} ≤ (1 + Nat.log 2 N) ^ w := by
  sorry

end BohnenblustHille
