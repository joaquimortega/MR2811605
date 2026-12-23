/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polar
public import BohnenblustHille.Blei
public import BohnenblustHille.Bayart

/-!
# The Bohnenblust–Hille inequality is hypercontractive

Theorem 1 of the paper, Corollary 1 and the remarks on the Sidon constant `S(m, n)`.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The inequality (14) in the proof of Theorem 1, with `|i^k| |b_i|²`, `b_i = c_{[i]} / |i|`.
The sum over `i_k` and `i^k` is written with `i = k.insertNth i_k i^k`. -/
theorem sum_sqrt_sum_classCard_mul_le {σ : Type*} [Fintype σ] {m : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous (m + 1)) (k : Fin (m + 1)) :
    ∑ a : σ, √(∑ i : Fin m → σ,
        (classCard i : ℝ) * ‖polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i)‖ ^ 2) ≤
      (1 + 1 / (m : ℝ)) ^ m * √2 ^ m * supNorm P := by
  sorry

/-- **Theorem 1** for a finite set of variables, and also for `m = 1`, where the constant is `1`. -/
theorem bohnenblustHille {σ : Type*} [Finite σ] {m : ℕ} {P : MvPolynomial σ ℂ} (hm : 1 ≤ m)
    (hP : P.IsHomogeneous m) :
    (∑ α ∈ P.support, ‖P.coeff α‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) * supNorm P := by
  sorry

/-- **Theorem 1.** Let `m > 1` (the paper supposes also `n > 1`, which is not needed). For every
`m`-homogeneous polynomial `∑ a_α z^α` on `ℂⁿ`,
`(∑ |a_α|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (1 + 1/(m-1))^{m-1} √m (√2)^{m-1} sup_{𝔻ⁿ} |∑ a_α z^α|`. -/
theorem theorem1 {m n : ℕ} (hm : 1 < m) (P : MvPolynomial (Fin n) ℂ)
    (hP : P.IsHomogeneous m) :
    (∑ α ∈ P.support, ‖P.coeff α‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) * supNorm P := by
  sorry

/-- The infimum in the definition of `S(m, n)` is attained: `|||P|||₁ ≤ S(m, n) ‖P‖_∞`. -/
theorem isLeast_sidonConst (m n : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      coeffSum P ≤ C * supNorm P} (sidonConst m n) := by
  sorry

theorem sidonConst_nonneg (m n : ℕ) : 0 ≤ sidonConst m n := by
  sorry

theorem coeffSum_le_sidonConst_mul {m n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) : coeffSum P ≤ sidonConst m n * supNorm P := by
  sorry

theorem one_le_sidonConst {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 1 ≤ sidonConst m n := by
  sorry

/-- `S(1, n) = 1`. -/
theorem sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1 := by
  sorry

/-- **Corollary 1**, inequality (6):
`S(m, n) ≤ (1 + 1/(m-1))^{m-1} √m (√2)^{m-1} binom(n+m-1, m)^{(m-1)/(2m)}` for `m > 1`
(the paper supposes also `n > 1`, which is not needed). -/
theorem corollary1 {m n : ℕ} (hm : 1 < m) :
    sidonConst m n ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) *
      ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) := by
  sorry

/-- Inequality (8), the trivial estimate `S(m, n) ≤ binom(n+m-1, m)^{1/2}`. -/
theorem sidonConst_le_sqrt_choose (m n : ℕ) : sidonConst m n ≤ √((n + m - 1).choose m) := by
  sorry

/-- Inequality (7): `S(m, n) ≤ C^m n^{(m-1)/2}` with an absolute constant `C`. -/
theorem exists_sidonConst_le_pow_mul :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m →
      sidonConst m n ≤ C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  sorry

/-- The Sidon constant `S(m, n)` is the unconditional basis constant of the monomials of degree `m`
in `H^∞(𝔻ⁿ)`. -/
theorem sidonConst_eq_unconditionalConst {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    sidonConst m n = unconditionalConst m n := by
  sorry

end BohnenblustHille
