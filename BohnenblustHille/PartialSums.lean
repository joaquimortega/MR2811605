/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Partial sums of the Dirichlet series of a bounded function

Lemma 4 of the paper (R. Balasubramanian, B. Calado, H. Queffélec, *The Bohr inequality for ordinary
Dirichlet series*, Lemma 1.1): the partial sums of the series of `f ∈ ℋ^∞` are bounded by
`C log N ‖f‖_∞`. The proof is by convolution on vertical lines with a kernel whose Fourier transform
is equal to `1` on `[-log N, log N]` and to `0` outside `(-log (N+1), log (N+1))`.
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The kernel `(cos (a x) - cos (b x)) / (π (b - a) x²)`, `0 < a < b`. -/
def trapezoidKernel (a b x : ℝ) : ℝ :=
  (Real.cos (a * x) - Real.cos (b * x)) / (Real.pi * (b - a) * x ^ 2)

theorem integrable_trapezoidKernel {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Integrable (trapezoidKernel a b) := by
  sorry

/-- `∫ |k| ≤ (2/π) (3 + log (b / (b - a)))`. -/
theorem integral_abs_trapezoidKernel_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x, |trapezoidKernel a b x| ≤ 2 / Real.pi * (3 + Real.log (b / (b - a))) := by
  sorry

/-- The Fourier transform of the kernel is `1` on `[-a, a]`. -/
theorem integral_trapezoidKernel_mul_exp_of_abs_le {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hξ : |ξ| ≤ a) :
    ∫ x : ℝ, (trapezoidKernel a b x : ℂ) * Complex.exp (-(x * ξ * Complex.I)) = 1 := by
  sorry

/-- The Fourier transform of the kernel is `0` outside `(-b, b)`. -/
theorem integral_trapezoidKernel_mul_exp_of_le_abs {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hξ : b ≤ |ξ|) :
    ∫ x : ℝ, (trapezoidKernel a b x : ℂ) * Complex.exp (-(x * ξ * Complex.I)) = 0 := by
  sorry

/-- If the Dirichlet series of `a` converges at the points of a half-plane, it converges absolutely
in a smaller one. -/
theorem IsHardyDirichlet.exists_summable {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ s : ℂ, σ₁ ≤ s.re →
      Summable (fun n : ℕ ↦ ‖a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖) ∧
      HasSum (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (f s) := by
  sorry

theorem IsHardyDirichlet.norm_le_halfPlaneSup {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a)
    {s : ℂ} (hs : 0 < s.re) : ‖f s‖ ≤ halfPlaneSup f := by
  sorry

/-- The partial sums as a convolution on the vertical line through `s`, `Re s > 0`. -/
theorem IsHardyDirichlet.dirichletPoly_eq_integral {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : IsHardyDirichlet f a) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    dirichletPoly a N s = ∫ x : ℝ,
      (trapezoidKernel (Real.log N) (Real.log (N + 1)) x : ℂ) * f (s + x * Complex.I) := by
  sorry

/-- **Lemma 4** (Balasubramanian, Calado, Queffélec). There is an absolute constant `C` such that
`‖∑_{n ≤ N} a_n n^{-s}‖_∞ ≤ C log N sup_{Re s > 0} |f(s)|` for every `f = ∑ a_n n^{-s}` in `ℋ^∞` and
every `N ≥ 2`. -/
theorem lemma4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a → ∀ N : ℕ, 2 ≤ N →
      dirichletSup a N ≤ C * Real.log N * halfPlaneSup f := by
  sorry

end BohnenblustHille
