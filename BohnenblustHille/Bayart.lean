/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polydisc

/-!
# Bayart's inequality

Lemma 2 of the paper (F. Bayart, *Hardy spaces of Dirichlet series and their composition
operators*, Theorem 9): on `m`-homogeneous polynomials the norm of `L²(𝕋ⁿ)` is at most `2^{m/2}`
times the norm of `L¹(𝕋ⁿ)`. The proof is the one indicated in the paper after the lemma: the
inequality of Hardy and Littlewood with the best constant (Mateljević, Vukotić) in one variable,
and iteration over the variables with Minkowski's inequality.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The inequality of Hardy and Littlewood with the best constant, for polynomials:
`(∑ |a_k|² / (k + 1))^{1/2} ≤ ‖p‖_{L¹(𝕋)}`. -/
theorem sqrt_sum_sq_norm_coeff_div_le_circleAverage (p : Polynomial ℂ) :
    √(∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 / (k + 1)) ≤
      Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 := by
  sorry

variable {σ : Type*} [Fintype σ]

/-- The operator `P ↦ P(z / √2)` is a contraction from `L¹(𝕋ⁿ)` to `L²(𝕋ⁿ)`. -/
theorem sqrt_sum_sq_norm_coeff_div_two_pow_le (P : MvPolynomial σ ℂ) :
    √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 / 2 ^ α.degree) ≤
      ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ := by
  sorry

/-- **Lemma 2** (Bayart). For every `m`-homogeneous polynomial,
`(∑ |a_α|²)^{1/2} ≤ (√2)^m ‖P‖_{L¹(μⁿ)}`. -/
theorem bayart {P : MvPolynomial σ ℂ} {m : ℕ} (hP : P.IsHomogeneous m) :
    √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) ≤
      √2 ^ m * ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ := by
  sorry

end BohnenblustHille
