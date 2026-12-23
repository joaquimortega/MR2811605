/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polydisc

/-!
# The symmetric multilinear form of a homogeneous polynomial

Section 2 of the paper: index sets, polarization, and the inequality (13) of L. A. Harris.
-/

open MvPolynomial
open scoped Nat

@[expose] public noncomputable section

namespace BohnenblustHille

variable {σ : Type*} {m : ℕ}

/-- Two indices are equivalent, `i ∼ j`, if and only if they give the same monomial. -/
theorem exists_perm_comp_eq_iff (i j : Fin m → σ) :
    (∃ τ : Equiv.Perm (Fin m), i ∘ τ = j) ↔ indexExponent i = indexExponent j := by
  sorry

theorem classCard_pos [Finite σ] (i : Fin m → σ) : 0 < classCard i := by
  sorry

/-- `|i| ≤ m |i^k|`, where `i^k` is the index `i` without its `k`-th entry. -/
theorem classCard_le_mul_classCard_removeNth [Finite σ] (i : Fin (m + 1) → σ) (k : Fin (m + 1)) :
    classCard i ≤ (m + 1) * classCard (k.removeNth i) := by
  sorry

/-- The monomials of an `m`-homogeneous polynomial are those of the indices of length `m`: a sum
over the exponents becomes a sum over the indices, divided by `|i|`. -/
theorem sum_support_eq_sum_index [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (F : (σ →₀ ℕ) → E)
    (hF : ∀ α, P.coeff α = 0 → F α = 0) :
    ∑ α ∈ P.support, F α =
      ∑ i : Fin m → σ, (classCard i : ℝ)⁻¹ • F (indexExponent i) := by
  sorry

/-- The form `B` is symmetric. -/
theorem polarForm_comp_perm [Fintype σ] (P : MvPolynomial σ ℂ) (z : Fin m → σ → ℂ)
    (τ : Equiv.Perm (Fin m)) : polarForm P (z ∘ τ) = polarForm P z := by
  sorry

/-- The form `B` restricted to the diagonal is `P`. -/
theorem polarForm_diag [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : σ → ℂ) :
    polarForm P (fun _ : Fin m ↦ z) = eval z P := by
  sorry

/-- **The inequality (13) of Harris.** Let `g` distribute the `m` entries of `B` among the points
`z⁽¹⁾, …, z⁽ᵏ⁾` of the closed polydisc, `m_j` of them to `z⁽ʲ⁾`. Then
`|B| ≤ (m_1! ⋯ m_k!) / (m_1^{m_1} ⋯ m_k^{m_k}) * m^m / m! * ‖P‖_∞`. -/
theorem harris [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) {k : ℕ}
    (g : Fin m → Fin k) (μ : Fin k → ℕ) (hμ : ∀ j, μ j = Fintype.card {l // g l = j})
    (z : Fin k → σ → ℂ) (hz : ∀ j i, ‖z j i‖ ≤ 1) :
    ‖polarForm P (fun l ↦ z (g l))‖ ≤
      (∏ j, ((μ j)! : ℝ) / (μ j : ℝ) ^ μ j) * ((m : ℝ) ^ m / (m ! : ℝ)) * supNorm P := by
  sorry

/-- The case of (13) used in the proof of Theorem 1: all the entries of `B` but one are equal. -/
theorem norm_polarForm_update_le [Fintype σ] {P : MvPolynomial σ ℂ} (hm : 2 ≤ m)
    (hP : P.IsHomogeneous m) (k : Fin m) {z w : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖polarForm P (Function.update (fun _ : Fin m ↦ z) k w)‖ ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * supNorm P := by
  sorry

end BohnenblustHille
