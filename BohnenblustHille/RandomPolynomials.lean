/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.BohrRadius
public import BohnenblustHille.RandomSigns

/-!
# The Bohr radius of the polydisc: upper estimates

Random homogeneous polynomials (Salem–Zygmund, Kahane) and their consequences: the right inequality
in (9), of Boas and Khavinson, formula (10), and the optimality of Corollary 1.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

/-- **Random homogeneous polynomials**: for every family `(c_α)` of coefficients, `|α| = m`, there
are signs such that `‖∑ ε_α c_α z^α‖_∞ ≤ 2 (2 n log(35 m) ∑ |c_α|²)^{1/2}`. -/
theorem exists_signs_supNorm_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    ∃ ε : (Fin n →₀ ℕ) → ℂ, (∀ α, ε α = 1 ∨ ε α = -1) ∧
      supNorm (∑ α ∈ P.support, monomial α (ε α * P.coeff α)) ≤
        2 * √(2 * n * Real.log (35 * m) * ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) := by
  sorry

/-- The estimate for the Bohr radius given by random polynomials with the coefficients
`m! / α!`. -/
theorem bohrRadius_pow_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bohrRadius n * n) ^ m ≤
      2 * √(2 * n * Real.log (35 * m) * (m.factorial * (n : ℝ) ^ m)) := by
  sorry

/-- The right inequality in (9), of Boas and Khavinson: `K_n ≤ 2 √(log n / n)` for `n > 1`. -/
theorem bohrRadius_le_two_mul_sqrt {n : ℕ} (hn : 1 < n) :
    bohrRadius n ≤ 2 * √(Real.log n / n) := by
  sorry

/-- **Formula (10)**: `K_n = b(n) √(log n / n)` with `γ ≤ b(n) ≤ 2`, `γ > 0` an absolute
constant. -/
theorem formula10 :
    ∃ γ : ℝ, 0 < γ ∧ ∃ b : ℕ → ℝ, ∀ n : ℕ, 1 < n →
      bohrRadius n = b n * √(Real.log n / n) ∧ γ ≤ b n ∧ b n ≤ 2 := by
  sorry

/-- Corollary 1 gives the right value of `S(m, n)` up to a factor less than `c^m`:
`binom(n+m-1, m)^{(m-1)/(2m)} ≤ c^m S(m, n)` for an absolute constant `c > 1`. -/
theorem exists_choose_rpow_le_pow_mul_sidonConst :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 < m → 1 < n →
      ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) ≤ c ^ m * sidonConst m n := by
  sorry

/-- The estimate `S(m, n) ≥ c^{-m} (n/m)^{(m-1)/2}`: for fixed `m` the order of growth in (7) is
the right one. -/
theorem exists_rpow_le_pow_mul_sidonConst :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 < m → 1 < n →
      ((n : ℝ) / m) ^ (((m : ℝ) - 1) / 2) ≤ c ^ m * sidonConst m n := by
  sorry

/-- **The exponent `2m/(m+1)` in (3) cannot be improved**: for `0 < q < 2m/(m+1)` there is no
constant `C`, independent of `n`, with `(∑ |a_α|^q)^{1/q} ≤ C ‖P‖_∞` for all `m`-homogeneous
polynomials. -/
theorem exists_mul_supNorm_lt_of_lt {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q)
    (hqm : q < 2 * m / (m + 1)) (C : ℝ) :
    ∃ n : ℕ, ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧
      C * supNorm P < (∑ α ∈ P.support, ‖P.coeff α‖ ^ q) ^ (1 / q) := by
  sorry

end BohnenblustHille
