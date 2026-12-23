/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs
public import TauCeti.Analysis.Fourier.Kronecker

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

/-- The point of the torus with given angles has coordinates of modulus one. -/
theorem norm_torusPoint (x : UnitAddTorus σ) (i : σ) : ‖torusPoint x i‖ = 1 := by
  simp [torusPoint]

/-- The parametrization of the torus is continuous. -/
theorem continuous_torusPoint : Continuous (torusPoint (σ := σ)) := by
  unfold torusPoint; fun_prop

section Norm

/-- `|P(z)| ≤ ∑ |a_α|` on the closed polydisc. -/
private lemma norm_eval_le_coeffSum (P : MvPolynomial σ ℂ) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖eval z P‖ ≤ coeffSum P := by
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hz i)

/-- The values of `P` on the polydisc are bounded. -/
theorem bddAbove_range_norm_eval (P : MvPolynomial σ ℂ) :
    BddAbove (Set.range fun z : polydisc σ ↦ ‖eval (z : σ → ℂ) P‖) := by
  refine ⟨coeffSum P, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact norm_eval_le_coeffSum P fun i ↦ (z.property i).le

theorem supNorm_nonneg (P : MvPolynomial σ ℂ) : 0 ≤ supNorm P :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- `|P(z)| ≤ ‖P‖_∞` on the closed polydisc. -/
theorem norm_eval_le_supNorm (P : MvPolynomial σ ℂ) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖eval z P‖ ≤ supNorm P := by
  have hc : Continuous fun r : ℝ ↦ ‖eval (fun i ↦ (r : ℂ) * z i) P‖ :=
    ((continuous_eval P).comp (by fun_prop)).norm
  have h : Filter.Tendsto (fun r : ℝ ↦ ‖eval (fun i ↦ (r : ℂ) * z i) P‖)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ‖eval z P‖) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r h1 h0
  refine le_ciSup (bddAbove_range_norm_eval P) (⟨_, fun i ↦ ?_⟩ : polydisc σ)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h0)]
  exact (mul_le_of_le_one_right (le_of_lt h0) (hz i)).trans_lt h1

private instance : Nonempty (polydisc σ) := ⟨⟨0, fun i ↦ by simp⟩⟩

/-- The maximum principle: a bound on the torus is a bound for `‖P‖_∞`. -/
theorem supNorm_le_of_forall_torus (P : MvPolynomial σ ℂ) {M : ℝ}
    (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z P‖ ≤ M) : supNorm P ≤ M := by
  classical
  have key (S : Finset σ) : ∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∀ i ∉ S, ‖z i‖ = 1) →
      ‖eval z P‖ ≤ M := by
    induction S using Finset.induction_on with
    | empty => exact fun z _ hz ↦ h z fun i ↦ hz i (Finset.notMem_empty i)
    | insert j S hj ih =>
      intro z hz1 hz2
      have hd : Differentiable ℂ fun w ↦ eval (Function.update z j w) P := by
        simp_rw [eval_eq]
        refine Differentiable.fun_sum fun α _ ↦ (differentiable_const _).mul ?_
        refine Differentiable.fun_finsetProd fun i _ ↦ Differentiable.pow ?_ _
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
      have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
        Metric.isBounded_ball hd.diffContOnCl (C := M) (fun w hw ↦ ?_) (z := z j) ?_
      · simpa using this
      · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
        refine ih _ (fun i ↦ ?_) fun i hi ↦ ?_
        · by_cases hij : i = j
          · subst hij; simp [hw]
          · simpa [Function.update_of_ne hij] using hz1 i
        · by_cases hij : i = j
          · subst hij; simp [hw]
          · simpa [Function.update_of_ne hij] using hz2 i (by simp [hij, hi])
      · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
        exact hz1 j
  refine ciSup_le fun z ↦ ?_
  let w : σ → ℂ := fun i ↦ if i ∈ P.vars then z.val i else 1
  have hw : eval z.val P = eval w P := eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [w, hi]) rfl
  rw [hw]
  refine key P.vars w (fun i ↦ ?_) fun i hi ↦ by simp [w, hi]
  by_cases hi : i ∈ P.vars
  · simpa [w, hi] using (z.property i).le
  · simp [w, hi]

/-- `‖P‖_∞` is attained on the torus. -/
theorem exists_torus_norm_eval_eq_supNorm (P : MvPolynomial σ ℂ) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖eval z P‖ = supNorm P := by
  have hK : IsCompact (Set.univ.pi fun _ : σ ↦ Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere _ _
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨fun _ ↦ 1, by simp⟩
    (continuous_eval P).norm.continuousOn
  have hz' (i) : ‖z i‖ = 1 := by simpa using hz i (Set.mem_univ i)
  exact ⟨z, hz', le_antisymm (norm_eval_le_supNorm P fun i ↦ (hz' i).le)
    (supNorm_le_of_forall_torus P fun w hw ↦ hmax (fun i _ ↦ by simpa using hw i))⟩

/-- `P(c z) = c ^ m P(z)` if `P` is `m`-homogeneous. -/
private lemma eval_mul_of_isHomogeneous {P : MvPolynomial σ ℂ} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : ℂ)
    (z : σ → ℂ) : eval (fun i ↦ c * z i) P = c ^ m * eval z P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have : α.sum (fun _ e ↦ e) = m := by
    rw [← hP (mem_support_iff.1 hα)]; exact DFunLike.congr_fun Finsupp.degree_eq_weight_one α
  rw [← this, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

/-- For a homogeneous polynomial of positive degree, `‖P‖_∞` is a value of `P` on the torus. -/
theorem exists_torus_eval_eq_supNorm {P : MvPolynomial σ ℂ} {m : ℕ} (hm : m ≠ 0)
    (hP : P.IsHomogeneous m) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ eval z P = (supNorm P : ℂ) := by
  obtain ⟨z, hz, hz'⟩ := exists_torus_norm_eval_eq_supNorm P
  obtain ⟨u, hu, hu'⟩ := RCLike.exists_norm_eq_mul_self (K := ℂ) (eval z P)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hm)
  have hc1 : ‖c‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg c) hm, ← norm_pow, hc, hu]
  refine ⟨fun i ↦ c * z i, fun i ↦ by rw [norm_mul, hc1, hz, one_mul], ?_⟩
  rw [eval_mul_of_isHomogeneous hP, hc, ← hz']
  exact hu'.symm

/-- `‖P‖_∞ ≤ ∑ |a_α|`. -/
theorem supNorm_le_coeffSum (P : MvPolynomial σ ℂ) : supNorm P ≤ coeffSum P :=
  ciSup_le fun z ↦ norm_eval_le_coeffSum P fun i ↦ (z.property i).le

/-- The weighted homogeneous components of `P` have norm at most `‖P‖_∞`. -/
theorem supNorm_weightedHomogeneousComponent_le (P : MvPolynomial σ ℂ) (w : σ → ℕ) (c : ℕ) :
    supNorm (weightedHomogeneousComponent w c P) ≤ supNorm P := by
  classical
  -- an order larger than all the weights and than `c`
  let M : ℕ := P.support.sup (Finsupp.weight w) + c + 1
  have hM : 0 < M := Nat.succ_pos _
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hM.ne'
  have hζ0 : ζ ≠ 0 := by rw [← norm_ne_zero_iff, hζ1]; exact one_ne_zero
  have horth (a : ℕ) (ha : a < M) :
      ∑ t ∈ Finset.range M, (ζ ^ t)⁻¹ ^ c * (ζ ^ t) ^ a = if a = c then (M : ℂ) else 0 := by
    split_ifs with h
    · subst h
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℂ)) fun t _ ↦ by
        rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hζ0), one_pow]]
      simp
    · have hc : c < M := by simp only [M]; omega
      have h1 (t : ℕ) : (ζ ^ t)⁻¹ ^ c * (ζ ^ t) ^ a = ((ζ ^ c)⁻¹ * ζ ^ a) ^ t := by
        rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm t c, mul_comm t a]
      simp_rw [h1]
      have hne : (ζ ^ c)⁻¹ * ζ ^ a ≠ 1 := fun h' ↦ h (hζ.pow_inj ha hc (by
        rwa [inv_mul_eq_one₀ (pow_ne_zero _ hζ0), eq_comm] at h'))
      rw [geom_sum_eq hne, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm c, mul_comm a,
        pow_mul, pow_mul, hζ.pow_eq_one]
      simp
  have hav (z : σ → ℂ) : (M : ℂ) * eval z (weightedHomogeneousComponent w c P) =
      ∑ t ∈ Finset.range M, (ζ ^ t)⁻¹ ^ c * eval (fun i ↦ (ζ ^ t) ^ w i * z i) P := by
    simp_rw [eval_eq (f := P), Finset.mul_sum]
    rw [Finset.sum_comm, weightedHomogeneousComponent_apply, map_sum, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hlt : Finsupp.weight w α < M := by
      have := Finset.le_sup (f := Finsupp.weight w) hα
      simp only [M]; omega
    have h2 (t : ℕ) : (ζ ^ t)⁻¹ ^ c * (P.coeff α * ∏ i ∈ α.support, ((ζ ^ t) ^ w i * z i) ^ α i) =
        ((ζ ^ t)⁻¹ ^ c * (ζ ^ t) ^ Finsupp.weight w α) *
          (P.coeff α * ∏ i ∈ α.support, z i ^ α i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_assoc t]
      simp_rw [pow_mul ζ t, Finset.prod_pow_eq_pow_sum]
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp_rw [smul_eq_mul, mul_comm (w _)]
      ring
    simp_rw [h2]
    rw [← Finset.sum_mul, horth _ hlt]
    split_ifs with h
    · rw [eval_monomial, Finsupp.prod]
    · simp
  refine ciSup_le fun z ↦ ?_
  have h3 : (M : ℝ) * ‖eval z.val (weightedHomogeneousComponent w c P)‖ ≤ M * supNorm P := by
    rw [← Complex.norm_natCast, ← norm_mul, hav]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (supNorm P) fun t _ ↦ ?_).trans
      (by simp))
    rw [norm_mul, norm_pow, norm_inv, norm_pow, hζ1]
    simp only [one_pow, inv_one, one_mul]
    refine norm_eval_le_supNorm P fun i ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, hζ1]
    simpa using (z.property i).le
  exact le_of_mul_le_mul_left h3 (by exact_mod_cast hM)

/-- The homogeneous components of `P` have norm at most `‖P‖_∞`. -/
theorem supNorm_homogeneousComponent_le (P : MvPolynomial σ ℂ) (m : ℕ) :
    supNorm (homogeneousComponent m P) ≤ supNorm P :=
  supNorm_weightedHomogeneousComponent_le P 1 m

/-- An `m`-homogeneous polynomial is at most `r ^ m ‖P‖_∞` on the polydisc of radius `r`. -/
theorem norm_eval_le_pow_mul_supNorm {P : MvPolynomial σ ℂ} {m : ℕ} (hP : P.IsHomogeneous m)
    {r : ℝ} (hr : 0 < r) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖eval z P‖ ≤ r ^ m * supNorm P := by
  have h : z = fun i ↦ (r : ℂ) * (z i / r) := by
    ext i; rw [mul_div_cancel₀]; exact_mod_cast hr.ne'
  rw [h, eval_mul_of_isHomogeneous hP, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  gcongr
  refine norm_eval_le_supNorm P fun i ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (div_le_one hr).2 (hz i)

end Norm

/-- **Parseval's identity** on the torus. -/
theorem sum_sq_norm_coeff_eq_integral [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 = ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ ^ 2 := by
  classical
  let e : (σ →₀ ℕ) → σ → ℤ := fun α i ↦ α i
  have he : Function.Injective e := fun α β h ↦ Finsupp.ext fun i ↦ by
    simpa [e] using congrFun h i
  have hev (x : UnitAddTorus σ) : eval (torusPoint x) P =
      ∑ α ∈ P.support, P.coeff α * UnitAddTorus.mFourier (e α) x := by
    rw [eval_eq']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [UnitAddTorus.mFourier, e, torusPoint, AddCircle.fourier_apply, AddCircle.toCircle_nsmul]
  have hsq (x : UnitAddTorus σ) : ((‖eval (torusPoint x) P‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ P.support, ∑ β ∈ P.support, P.coeff α * (starRingEnd ℂ) (P.coeff β) *
        UnitAddTorus.mFourier (e α - e β) x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hev, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg, map_mul]
    ring
  have hint (f : C(UnitAddTorus σ, ℂ)) : MeasureTheory.Integrable f :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hsq]
  rw [MeasureTheory.integral_finsetSum _ fun α _ ↦ MeasureTheory.integrable_finsetSum _
    fun β _ ↦ (hint _).const_mul _]
  push_cast
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun β _ ↦ (hint _).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier, sub_eq_zero,
    he.eq_iff]
  simp [hα, Complex.mul_conj']

/-- `∑ |a_α|² ≤ ‖P‖_∞²`. -/
theorem sum_sq_norm_coeff_le_supNorm_sq [Finite σ] (P : MvPolynomial σ ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 ≤ supNorm P ^ 2 := by
  cases nonempty_fintype σ
  rw [sum_sq_norm_coeff_eq_integral]
  have hc : Continuous fun x : UnitAddTorus σ ↦ ‖eval (torusPoint x) P‖ ^ 2 :=
    ((continuous_eval P).comp (by unfold torusPoint; fun_prop)).norm.pow 2
  refine (MeasureTheory.integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (MeasureTheory.integrable_const (supNorm P ^ 2)) fun x ↦ ?_).trans (by simp)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_eval_le_supNorm P fun i ↦ (norm_torusPoint x i).le) 2

/-- `|a_α| ≤ ‖P‖_∞`. -/
theorem norm_coeff_le_supNorm [Finite σ] (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    ‖P.coeff α‖ ≤ supNorm P := by
  by_cases h : α ∈ P.support
  · exact le_of_sq_le_sq ((Finset.single_le_sum (f := fun α ↦ ‖P.coeff α‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) h).trans (sum_sq_norm_coeff_le_supNorm_sq P)) (supNorm_nonneg P)
  · rw [notMem_support_iff.1 h, norm_zero]; exact supNorm_nonneg P

theorem supNorm_eq_zero_iff [Finite σ] (P : MvPolynomial σ ℂ) : supNorm P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ MvPolynomial.ext _ _ fun α ↦ ?_, fun h ↦ ?_⟩
  · have := norm_coeff_le_supNorm P α
    rw [h] at this
    simpa using this
  · exact le_antisymm ((supNorm_le_coeffSum P).trans (by simp [h, coeffSum])) (supNorm_nonneg P)

/-- An `m`-homogeneous polynomial in `n` variables has at most `binom(n+m-1, m)` monomials. -/
theorem card_support_le_choose {n m : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous m) :
    P.support.card ≤ (n + m - 1).choose m := by
  classical
  have hsub : P.support ⊆ (Finset.univ : Finset (Fin n)).finsuppAntidiag m := fun s hs ↦ by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [← Finsupp.sum_fintype s (fun _ c ↦ c) (fun _ ↦ rfl)]
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hP (mem_support_iff.1 hs)
  simpa [Finset.card_finsuppAntidiag_nat_eq_choose] using Finset.card_le_card hsub

end BohnenblustHille
