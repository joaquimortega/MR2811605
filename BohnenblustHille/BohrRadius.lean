/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.MainTheorem

/-!
# The Bohr radius of the polydisc: lower estimates

Section 4 of the paper: the lemma of F. Wiener, the lower estimates of the Bohr radius `K_n`
(Theorem 2, the left inequality in (9) and the asymptotic estimate `b(n) ≥ 1/√2 + o(1)`), and the
relation between `K_n` and the unconditional basis constants.
-/

open MvPolynomial Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-- **Lemma 3** (F. Wiener). If `‖P‖_∞ ≤ 1` and `P = ∑ P_m` is the expansion in homogeneous
polynomials, then `‖P_m‖_∞ ≤ 1 - |P_0|²` for every `m > 0`. -/
theorem wiener {σ : Type*} [Finite σ] {P : MvPolynomial σ ℂ} (hP : supNorm P ≤ 1) {m : ℕ}
    (hm : 0 < m) : supNorm (homogeneousComponent m P) ≤ 1 - ‖P.coeff 0‖ ^ 2 := by
  sorry

/-- The supremum in the definition of `K_n` is attained: `K_n` is the largest `r > 0` with the
property of the definition. -/
theorem isGreatest_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {r : ℝ | 0 < r ∧ ∀ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ,
      (∀ i, ‖z i‖ < r) → ∑ α ∈ P.support, ‖P.coeff α * ∏ i, z i ^ α i‖ ≤ supNorm P}
      (bohrRadius n) := by
  sorry

/-- The definition of `K_n` in terms of the homogeneous components: for `0 < r ≤ K_n`,
`∑ |a_α| r^{|α|} ≤ ‖P‖_∞`. -/
theorem sum_norm_coeff_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrK : r ≤ bohrRadius n) (P : MvPolynomial (Fin n) ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ α.degree ≤ supNorm P := by
  sorry

/-- If `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2`, then `r ≤ K_n`. -/
theorem le_bohrRadius_of_tsum_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hs : Summable fun m : ℕ ↦ r ^ (m + 1) * sidonConst (m + 1) n)
    (h : ∑' m : ℕ, r ^ (m + 1) * sidonConst (m + 1) n ≤ 1 / 2) : r ≤ bohrRadius n := by
  sorry

/-- `K_n ≤ 1/3`. -/
theorem bohrRadius_le_one_third {n : ℕ} (hn : 1 ≤ n) : bohrRadius n ≤ 1 / 3 := by
  sorry

/-- The theorem of M. Riesz, I. Schur and F. Wiener: the classical Bohr radius is `1/3`. -/
theorem bohrRadius_one : bohrRadius 1 = 1 / 3 := by
  sorry

/-- The left inequality in (9), of Boas and Khavinson: `K_n ≥ (1/3) √(1/n)`. -/
theorem one_third_mul_sqrt_le_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 * √(1 / n) ≤ bohrRadius n := by
  sorry

/-- **Theorem 2.** `K_n ≥ γ √(log n / n)` for an absolute constant `γ > 0`. -/
theorem theorem2 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → γ * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- The estimate `b(n) ≥ 1/√2 + o(1)`, in the form: for every `c < 1/√2`,
`K_n ≥ c √(log n / n)` for `n` large. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ} (hc : c < 1 / √2) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- The estimate `b(n) ≥ 1/√2 + o(1)` for `b(n) = K_n / √(log n / n)`. -/
theorem exists_tendsto_zero_le_bohrRadius_div :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n → 1 / √2 + ε n ≤ bohrRadius n / √(Real.log n / n) := by
  sorry

/-- The relation between the Bohr radius and the unconditional basis constants `C_m` of the
monomials of degree `m`, lower estimate: `K_n ≥ 1 / (3 sup_m C_m^{1/m})`. -/
theorem one_div_three_mul_iSup_le_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    1 / (3 * ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))) ≤ bohrRadius n := by
  sorry

/-- The relation between the Bohr radius and the unconditional basis constants `C_m` of the
monomials of degree `m`, upper estimate: `K_n ≤ min(1/3, 1 / sup_m C_m^{1/m})`. -/
theorem bohrRadius_le_min_one_div_iSup {n : ℕ} (hn : 1 ≤ n) :
    bohrRadius n ≤
      min (1 / 3) (1 / ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))) := by
  sorry

end BohnenblustHille
