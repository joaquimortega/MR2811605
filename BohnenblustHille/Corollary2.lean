/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.SidonLower
public import BohnenblustHille.PartialSums

/-!
# Absolute convergence of the Dirichlet series of bounded functions

Corollary 2 of the paper, deduced from Theorem 3 and Lemma 4 as in Section 5.
-/

open Finset Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The numbers `exp(-ε √(log 4^k log log 4^k))` are summable. -/
theorem summable_exp_neg_mul_logScale {ε : ℝ} (hε : 0 < ε) :
    Summable fun k : ℕ ↦ Real.exp (-ε * logScale ((4 : ℝ) ^ k)) := by
  sorry

/-- **Corollary 2**, first half: if `c < 1/√2`, then
`∑ |a_n| n^{-1/2} exp(c √(log n log log n)) < ∞` for every `∑ a_n n^{-s}` in `ℋ^∞`. -/
theorem summable_of_lt {c : ℝ} (hc : c < 1 / √2) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  sorry

/-- **Corollary 2**, second half: if `c > 1/√2`, the series diverges for some `∑ a_n n^{-s}` in
`ℋ^∞`. -/
theorem exists_not_summable_of_gt {c : ℝ} (hc : 1 / √2 < c) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a ∧
      ¬ Summable fun n : ℕ ↦
        ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  sorry

/-- **Corollary 2.** The supremum of the set of real numbers `c` such that
`∑ |a_n| n^{-1/2} exp(c √(log n log log n)) < ∞` for every `∑ a_n n^{-s}` in `ℋ^∞` equals
`1/√2`. -/
theorem corollary2 :
    IsLUB {c : ℝ | ∀ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a →
      Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) *
        Real.exp (c * √(Real.log n * Real.log (Real.log n)))} (1 / √2) := by
  sorry

/-- The Dirichlet series of the functions of `ℋ^∞` converge absolutely on the line `Re s = 1/2`. -/
theorem summable_norm_mul_rpow_neg_half {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  sorry

end BohnenblustHille
