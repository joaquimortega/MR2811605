/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Blei
public import BohnenblustHille.Bayart

/-!
# The multilinear inequality

The inequality (1) of Bohnenblust and Hille for `m`-linear forms, with the constant
`C_m ≤ (√2)^{m-1}` of Davie and Kaijser, (2). The paper quotes it in the introduction, and does not
use it; here it follows from Lemmas 1 and 2. For `m = 2` it is Littlewood's `4/3`-inequality.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

section Helpers

variable {σ : Type*}

/-- The exponent of `∏_l z_{(l, i_l)}`. -/
private def pairExponent {n : ℕ} (i : Fin n → σ) : Fin n × σ →₀ ℕ := ∑ l, Finsupp.single (l, i l) 1

/-- Different indices give different monomials in the variables `(l, x)`. -/
private lemma pairExponent_injective {n : ℕ} :
    Function.Injective (pairExponent (σ := σ) (n := n)) := by
  classical
  intro i j h
  ext l
  have := DFunLike.congr_fun h (l, i l)
  by_contra hne
  simp only [pairExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq] at this
  rw [Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp),
    Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp)] at this
  simp [Ne.symm hne] at this

/-- `∏_l z_{(l, i_l)}` has degree `n`. -/
private lemma degree_pairExponent {n : ℕ} (i : Fin n → σ) : (pairExponent i).degree = n := by
  simp [pairExponent, map_sum]

/-- The value of the monomial `∏_l z_{(l, i_l)}`. -/
private lemma prod_pairExponent {n : ℕ} (z : Fin n × σ → ℂ) (i : Fin n → σ) :
    ((pairExponent i).prod fun a e ↦ z a ^ e) = ∏ l, z (l, i l) := by
  rw [pairExponent, ← Finsupp.prod_finsetSum_index (by simp) (by simp [pow_add])]
  simp

end Helpers

/-- **Inequalities (1) and (2)**: if the `m`-linear form with coefficients `b_i` is bounded by `M`
on the polydiscs, then `(∑ |b_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (√2)^{m-1} M`. -/
theorem bohnenblustHille_multilinear {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m)
    (b : (Fin m → σ) → ℂ) {M : ℝ}
    (hM : ∀ z : Fin m → σ → ℂ, (∀ k i, ‖z k i‖ < 1) → ‖∑ i, b i * ∏ k, z k (i k)‖ ≤ M) :
    (∑ i, ‖b i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤ √2 ^ (m - 1) * M := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (fun _ _ ↦ 0) (by simp))
  have hm0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  -- the closed polydiscs
  have hM' (z : Fin (n + 1) → σ → ℂ) (hz : ∀ k i, ‖z k i‖ ≤ 1) :
      ‖∑ i, b i * ∏ k, z k (i k)‖ ≤ M := by
    have hc : Continuous fun r : ℝ ↦ ‖∑ i, b i * ∏ k, ((r : ℂ) * z k (i k))‖ := by fun_prop
    have h : Filter.Tendsto (fun r : ℝ ↦ ‖∑ i, b i * ∏ k, ((r : ℂ) * z k (i k))‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ‖∑ i, b i * ∏ k, z k (i k)‖) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r h1 h0
    refine hM (fun k i ↦ (r : ℂ) * z k i) fun k i ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h0)]
    exact (mul_le_of_le_one_right (le_of_lt h0) (hz k i)).trans_lt h1
  have h3 (k : Fin (n + 1)) : ∑ a, √(∑ i with i k = a, ‖b i‖ ^ 2) ≤ √2 ^ n * M := by
    let Q : σ → MvPolynomial (Fin n × σ) ℂ := fun a ↦ ∑ i : Fin n → σ,
      monomial (pairExponent i) (b (k.insertNth (α := fun _ ↦ σ) a i))
    have hQ (a) : (Q a).IsHomogeneous n :=
      IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_monomial _ (degree_pairExponent i)
    have hcoeff (a i) : (Q a).coeff (pairExponent i) =
        b (k.insertNth (α := fun _ ↦ σ) a i) := by
      simp [Q, coeff_monomial, pairExponent_injective.eq_iff]
    have hev (a) (z : Fin n × σ → ℂ) : eval z (Q a) =
        ∑ i : Fin n → σ, b (k.insertNth (α := fun _ ↦ σ) a i) * ∏ l, z (l, i l) := by
      simp only [Q, map_sum, eval_monomial, prod_pairExponent]
    have h1 (a) : √(∑ i with i k = a, ‖b i‖ ^ 2) ≤
        √2 ^ n * ∫ x : UnitAddTorus (Fin n × σ), ‖eval (torusPoint x) (Q a)‖ := by
      refine le_trans (le_of_eq ?_) (bayart (hQ a))
      congr 1
      rw [Finset.sum_filter, sum_insertNth k, Finset.sum_eq_single a
        (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp only [Fin.insertNth_apply_same, ite_true]
      rw [Finset.sum_subset (s₁ := (Q a).support)
        (s₂ := Finset.univ.image (pairExponent (σ := σ) (n := n)))]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ pairExponent_injective h]
        simp_rw [hcoeff]
      · intro α hα
        by_contra hne
        refine mem_support_iff.1 hα ?_
        simp only [Q, coeff_sum, coeff_monomial]
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hne ?_
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩
      · intro α _ hα
        rw [notMem_support_iff.1 hα]; simp
    have hcont (a : σ) : Continuous fun x : UnitAddTorus (Fin n × σ) ↦
        ‖eval (torusPoint x) (Q a)‖ :=
      ((continuous_eval _).comp continuous_torusPoint).norm
    have h2 (x : UnitAddTorus (Fin n × σ)) : ∑ a, ‖eval (torusPoint x) (Q a)‖ ≤ M := by
      choose l hl hl' using fun a ↦ RCLike.exists_norm_eq_mul_self (K := ℂ)
        (eval (torusPoint x) (Q a))
      have h4 : ∑ i, b i * ∏ j, (k.insertNth (α := fun _ ↦ σ → ℂ) l
          fun j s ↦ torusPoint x (j, s)) j (i j) =
          ((∑ a, ‖eval (torusPoint x) (Q a)‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, sum_insertNth k]
        refine Finset.sum_congr rfl fun a _ ↦ ((hl' a).trans ?_).symm
        rw [hev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_succAbove _ k]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have h5 := hM' (k.insertNth (α := fun _ ↦ σ → ℂ) l fun j s ↦ torusPoint x (j, s)) (by
        intro j s
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨j, rfl⟩
        · simp [hl]
        · simp [norm_torusPoint])
      rw [h4, Complex.norm_real] at h5
      exact (le_abs_self _).trans h5
    have hint (a) := (hcont a).integrable_of_hasCompactSupport (μ := MeasureTheory.volume)
      (.of_compactSpace _)
    calc _ ≤ ∑ a, √2 ^ n * ∫ x : UnitAddTorus (Fin n × σ), ‖eval (torusPoint x) (Q a)‖ :=
          Finset.sum_le_sum fun a _ ↦ h1 a
      _ = √2 ^ n * ∫ x : UnitAddTorus (Fin n × σ), ∑ a, ‖eval (torusPoint x) (Q a)‖ := by
          rw [← Finset.mul_sum, MeasureTheory.integral_finsetSum _ fun a _ ↦ hint a]
      _ ≤ √2 ^ n * ∫ _x : UnitAddTorus (Fin n × σ), M :=
          mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono
            (MeasureTheory.integrable_finsetSum _ fun a _ ↦ hint a)
            (MeasureTheory.integrable_const _) h2) (by positivity)
      _ = _ := by simp
  calc _ ≤ _ := blei b
    _ ≤ ∏ _k : Fin (n + 1), (√2 ^ n * M) ^ (1 / (n + 1 : ℕ) : ℝ) := by
        gcongr with k _
        exact h3 k
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one,
          Nat.add_sub_cancel]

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
  rw [hs fun i j ↦ ‖b i j‖ ^ (2 * (2 : ℕ) / ((2 : ℕ) + 1) : ℝ)] at h
  norm_num at h ⊢
  exact h

end BohnenblustHille
