/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Blei
public import BohnenblustHille.Bayart
public import BohnenblustHille.Polar

/-!
# The multilinear inequality

The inequality (1) of Bohnenblust and Hille for `m`-linear forms, with the constant
`C_m ≤ (√2)^{m-1}` of Davie and Kaijser, (2) (`bohnenblustHille_multilinear`). A. Defant,
L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Bohnenblust–Hille inequality for
homogeneous polynomials is hypercontractive*, Ann. of Math. (2) **174** (2011), 485–497, quote it
in the introduction and do not use it; here it follows from Lemmas 1 and 2. For `m = 2` it is
Littlewood's `4/3`-inequality (`littlewood_four_thirds`).

The `k`-th factor of Blei's inequality is estimated by Bayart's inequality, applied to the
polynomials obtained by putting a basis vector in the `k`-th place of the form.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

section Helpers

variable {σ : Type*}

/-- The exponent of `∏_l z_{(l, i_l)}`, the monomial of the index `l ↦ (l, i_l)`. -/
private def pairExponent {n : ℕ} (i : Fin n → σ) : Fin n × σ →₀ ℕ := indexExponent fun l ↦ (l, i l)

/-- Different indices give different monomials in the variables `(l, x)`. -/
private lemma pairExponent_injective {n : ℕ} :
    Function.Injective (pairExponent (σ := σ) (n := n)) := by
  classical
  intro i j h
  ext l
  have := DFunLike.congr_fun h (l, i l)
  by_contra hne
  simp only [pairExponent, indexExponent, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq] at this
  rw [Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp),
    Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp)] at this
  simp [Ne.symm hne] at this

/-- The polynomial in the variables `(l, x)`, `l ≠ k`, obtained from the `m`-linear form with
coefficients `b` by putting `e^{(a)}` in the `k`-th place. -/
private def formSlice [Fintype σ] {n : ℕ} (b : (Fin (n + 1) → σ) → ℂ) (k : Fin (n + 1)) (a : σ) :
    MvPolynomial (Fin n × σ) ℂ :=
  ∑ i : Fin n → σ, monomial (pairExponent i) (b (k.insertNth (α := fun _ ↦ σ) a i))

/-- The polynomial `formSlice b k a` is `n`-homogeneous. -/
private lemma formSlice_isHomogeneous [Fintype σ] {n : ℕ} (b : (Fin (n + 1) → σ) → ℂ)
    (k : Fin (n + 1)) (a : σ) : (formSlice b k a).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_monomial _ (degree_indexExponent _)

/-- The sum of the squares of the coefficients of `formSlice b k a`. -/
private lemma sum_sq_norm_coeff_formSlice [Fintype σ] [DecidableEq σ] {n : ℕ}
    (b : (Fin (n + 1) → σ) → ℂ) (k : Fin (n + 1)) (a : σ) :
    ∑ α ∈ (formSlice b k a).support, ‖(formSlice b k a).coeff α‖ ^ 2 =
      ∑ i with i k = a, ‖b i‖ ^ 2 := by
  have hcoeff (i) : (formSlice b k a).coeff (pairExponent i) =
      b (k.insertNth (α := fun _ ↦ σ) a i) := by
    simp [formSlice, coeff_monomial, pairExponent_injective.eq_iff]
  rw [sum_filter_apply_eq, Finset.sum_subset (s₁ := (formSlice b k a).support)
    (s₂ := Finset.univ.image (pairExponent (σ := σ) (n := n)))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ pairExponent_injective h]
    simp_rw [hcoeff]
  · intro α hα
    by_contra hne
    refine mem_support_iff.1 hα ?_
    simp only [formSlice, coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hne ?_
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩
  · intro α _ hα
    rw [notMem_support_iff.1 hα]; simp

/-- `∑_a w_a Q_a(z)`, with `Q_a = formSlice b k a`, is the value of the `m`-linear form with `w` in
the `k`-th place. -/
private lemma sum_mul_eval_formSlice [Fintype σ] {n : ℕ} (b : (Fin (n + 1) → σ) → ℂ)
    (k : Fin (n + 1)) (w : σ → ℂ) (z : Fin n × σ → ℂ) :
    ∑ a, w a * eval z (formSlice b k a) =
      ∑ i, b i * ∏ j, (k.insertNth (α := fun _ ↦ σ → ℂ) w fun j s ↦ z (j, s)) j (i j) := by
  rw [sum_insertNth k]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [formSlice, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_monomial, pairExponent, ← prod_apply_eq, Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

end Helpers

/-- **Inequalities (1) and (2)**: if the `m`-linear form with coefficients `b_i` is bounded by `M`
on the polydiscs, then `(∑ |b_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (√2)^{m-1} M`. -/
theorem bohnenblustHille_multilinear {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m)
    (b : (Fin m → σ) → ℂ) {M : ℝ}
    (hM : ∀ z : Fin m → σ → ℂ, (∀ k i, ‖z k i‖ < 1) → ‖∑ i, b i * ∏ k, z k (i k)‖ ≤ M) :
    (∑ i, ‖b i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤ √2 ^ (m - 1) * M := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  -- the closed polydiscs
  have hM' (z : Fin (n + 1) → σ → ℂ) (hz : ∀ k i, ‖z k i‖ ≤ 1) :
      ‖∑ i, b i * ∏ k, z k (i k)‖ ≤ M := by
    refine le_on_closure (s := Set.univ.pi fun _ : Fin (n + 1) ↦ Set.univ.pi fun _ : σ ↦
      Metric.ball (0 : ℂ) 1) (f := fun z : Fin (n + 1) → σ → ℂ ↦ ‖∑ i, b i * ∏ k, z k (i k)‖)
      (fun w hw ↦ hM w fun k i ↦ mem_ball_zero_iff.1 (hw k trivial i trivial))
      (by fun_prop) continuousOn_const ?_
    simpa [closure_pi_set, closure_ball] using hz
  have h3 (k : Fin (n + 1)) : ∑ a, √(∑ i with i k = a, ‖b i‖ ^ 2) ≤ √2 ^ n * M := by
    simp_rw [← sum_sq_norm_coeff_formSlice b k]
    refine sum_sqrt_sum_sq_norm_coeff_le (formSlice_isHomogeneous b k) fun x l hl ↦ ?_
    rw [sum_mul_eval_formSlice]
    refine hM' _ fun j s ↦ ?_
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨j, rfl⟩
    · simp [hl]
    · simp [norm_torusPoint]
  rw [Nat.add_sub_cancel]
  exact blei_le_of_forall_sum_le (Nat.le_add_left 1 n) b h3

/-- **Littlewood's `4/3`-inequality**, with the constant `√2`. -/
theorem littlewood_four_thirds {σ : Type*} [Fintype σ] (b : σ → σ → ℂ) {M : ℝ}
    (hM : ∀ z w : σ → ℂ, (∀ i, ‖z i‖ < 1) → (∀ i, ‖w i‖ < 1) →
      ‖∑ i, ∑ j, b i j * (z i * w j)‖ ≤ M) :
    (∑ i, ∑ j, ‖b i j‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ √2 * M := by
  have hs {E : Type} [AddCommMonoid E] (F : σ → σ → E) :
      ∑ i : Fin 2 → σ, F (i 0) (i 1) = ∑ i, ∑ j, F i j := by
    rw [← (finTwoArrowEquiv σ).symm.sum_comp, Fintype.sum_prod_type]
    simp
  have h := bohnenblustHille_multilinear (m := 2) (by norm_num) (fun i ↦ b (i 0) (i 1)) (M := M)
    fun z hz ↦ by
    simp only [Fin.prod_univ_two]
    rw [hs fun i j ↦ b i j * (z 0 i * z 1 j)]
    exact hM _ _ (hz 0) (hz 1)
  have h43 : (2 * (2 : ℕ) / ((2 : ℕ) + 1) : ℝ) = 4 / 3 := by norm_num
  have h34 : (((2 : ℕ) + 1) / (2 * (2 : ℕ)) : ℝ) = 3 / 4 := by norm_num
  rw [h43, h34, hs fun i j ↦ ‖b i j‖ ^ (4 / 3 : ℝ), show 2 - 1 = 1 from rfl, pow_one] at h
  exact h

end BohnenblustHille
