/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Polynomials on the polydisc

Basic facts on the norm `‖P‖_∞` (`supNorm`): it is attained on the torus, and it does not increase
when a polynomial is replaced by one of its (weighted) homogeneous components.
-/

open MvPolynomial MeasureTheory

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The measure of the circle `ℝ/ℤ` is `1`. -/
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

variable {σ : Type*}

section Norm

/-- The values of `P` on the polydisc are bounded. -/
theorem bddAbove_range_norm_eval (P : MvPolynomial σ ℂ) :
    BddAbove (Set.range fun z : polydisc σ ↦ ‖eval (z : σ → ℂ) P‖) := by
  sorry

theorem supNorm_nonneg (P : MvPolynomial σ ℂ) : 0 ≤ supNorm P := by
  sorry

/-- `|P(z)| ≤ ‖P‖_∞` on the closed polydisc. -/
theorem norm_eval_le_supNorm (P : MvPolynomial σ ℂ) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖eval z P‖ ≤ supNorm P := by
  sorry

/-- The maximum principle: a bound on the torus is a bound for `‖P‖_∞`. -/
theorem supNorm_le_of_forall_torus (P : MvPolynomial σ ℂ) {M : ℝ}
    (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z P‖ ≤ M) : supNorm P ≤ M := by
  sorry

/-- `‖P‖_∞` is attained on the torus. -/
theorem exists_torus_norm_eval_eq_supNorm (P : MvPolynomial σ ℂ) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖eval z P‖ = supNorm P := by
  sorry

/-- For a homogeneous polynomial of positive degree, `‖P‖_∞` is a value of `P` on the torus. -/
theorem exists_torus_eval_eq_supNorm {P : MvPolynomial σ ℂ} {m : ℕ} (hm : m ≠ 0)
    (hP : P.IsHomogeneous m) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ eval z P = (supNorm P : ℂ) := by
  sorry

theorem supNorm_eq_zero_iff [Finite σ] (P : MvPolynomial σ ℂ) : supNorm P = 0 ↔ P = 0 := by
  sorry

/-- `|a_α| ≤ ‖P‖_∞`. -/
theorem norm_coeff_le_supNorm [Finite σ] (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    ‖P.coeff α‖ ≤ supNorm P := by
  sorry

/-- `‖P‖_∞ ≤ ∑ |a_α|`. -/
theorem supNorm_le_coeffSum (P : MvPolynomial σ ℂ) : supNorm P ≤ coeffSum P := by
  sorry

/-- The weighted homogeneous components of `P` have norm at most `‖P‖_∞`. -/
theorem supNorm_weightedHomogeneousComponent_le (P : MvPolynomial σ ℂ) (w : σ → ℕ) (c : ℕ) :
    supNorm (weightedHomogeneousComponent w c P) ≤ supNorm P := by
  sorry

/-- The homogeneous components of `P` have norm at most `‖P‖_∞`. -/
theorem supNorm_homogeneousComponent_le (P : MvPolynomial σ ℂ) (m : ℕ) :
    supNorm (homogeneousComponent m P) ≤ supNorm P := by
  sorry

/-- An `m`-homogeneous polynomial is at most `r ^ m ‖P‖_∞` on the polydisc of radius `r`. -/
theorem norm_eval_le_pow_mul_supNorm {P : MvPolynomial σ ℂ} {m : ℕ} (hP : P.IsHomogeneous m)
    {r : ℝ} (hr : 0 < r) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖eval z P‖ ≤ r ^ m * supNorm P := by
  sorry

end Norm

/-- **Parseval's identity** on the torus. -/
theorem sum_sq_norm_coeff_eq_integral [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 = ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ ^ 2 := by
  sorry

/-- `∑ |a_α|² ≤ ‖P‖_∞²`. -/
theorem sum_sq_norm_coeff_le_supNorm_sq [Finite σ] (P : MvPolynomial σ ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 ≤ supNorm P ^ 2 := by
  sorry

/-- An `m`-homogeneous polynomial in `n` variables has at most `binom(n+m-1, m)` monomials. -/
theorem card_support_le_choose {n m : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous m) :
    P.support.card ≤ (n + m - 1).choose m := by
  sorry

end BohnenblustHille
