/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.MainTheorem
public import BohnenblustHille.BohrCorrespondence
public import BohnenblustHille.SmoothNumbers

/-!
# The Sidon constant of `{log n : n ≤ N}`: upper estimate

The upper estimate in Theorem 3, with the method of Konyagin and Queffélec and of R. de la Bretèche:
the integers `n ≤ N` are written `n = k l`, where the prime factors of `k` are small and those of
`l` are large, and Theorem 1 is applied to the polynomials of the parts `l` with `m` prime factors.
The file also contains elementary properties of the function `√(log x log log x)`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-! ### The function `√(log x log log x)` -/

/-- `√(log x log log x)` is positive for `x > e`. -/
theorem logScale_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < logScale x := by
  have h1 : 1 < Real.log x := by
    rwa [Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx)]
  exact Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos h1))

/-- `logScale x = 0` for `1 ≤ x ≤ e`. -/
theorem logScale_eq_zero {x : ℝ} (h1 : 1 ≤ x) (hx : x ≤ Real.exp 1) : logScale x = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) ?_)
  exact Real.log_nonpos (Real.log_nonneg h1) (by rwa [Real.log_le_iff_le_exp (by linarith)])

/-- `logScale` is nondecreasing on `[1, ∞)`. -/
theorem monotoneOn_logScale : MonotoneOn logScale (Set.Ici 1) := by
  intro x hx y _ hxy
  rcases le_total x (Real.exp 1) with h | h
  · rw [logScale_eq_zero hx h]; exact Real.sqrt_nonneg _
  · have hx0 : 0 < x := (Real.exp_pos 1).trans_le h
    have h1 : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
    have h2 := Real.log_le_log hx0 hxy
    exact Real.sqrt_le_sqrt (mul_le_mul h2 (Real.log_le_log (by linarith) h2)
      (Real.log_nonneg h1) (by linarith))

/-- `logScale x ≥ √(log x)` for `x ≥ e^e`. -/
theorem sqrt_log_le_logScale {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    √(Real.log x) ≤ logScale x := by
  have hx0 := (Real.exp_pos _).trans_le hx
  have h1 : Real.exp 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have h2 : 1 ≤ Real.log (Real.log x) := by
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right ((Real.exp_pos 1).le.trans h1) h2)

/-! ### The upper estimate -/

/-- Let `R` consist of integers with `m ≥ 1` prime factors, all in `J`. If the polynomial with the
coefficients `b_l`, `l ∈ R`, in the variables `z_p`, `p ∈ J`, is at most `M` on the torus, then
`∑_{l ∈ R} |b_l| ≤ e √m (√2)^m #R^{(m-1)/(2m)} M`. -/
private theorem sum_norm_le_of_supNorm_le {J R : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (b : ℕ → ℂ)
    (hR0 : ∀ l ∈ R, l ≠ 0) (hRm : ∀ l ∈ R, Ω l = m) (hRJ : ∀ l ∈ R, l.primeFactors ⊆ J)
    {M : ℝ} (hM : ∀ z : J → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖∑ l ∈ R, b l * ∏ j : J, z j ^ l.factorization j‖ ≤ M) :
    ∑ l ∈ R, ‖b l‖ ≤ Real.exp 1 * √m * √2 ^ m * (#R : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * M := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set e : ℕ → (J →₀ ℕ) := fun l ↦ l.factorization.subtypeDomain (· ∈ J) with he
  have hsupp : ∀ l ∈ R, l.factorization.support ⊆ J := fun l hl ↦ by
    rw [Nat.support_factorization]; exact hRJ l hl
  have he_inj : Set.InjOn e R := by
    intro l hl l' hl' h
    refine Nat.factorization_inj (hR0 l hl) (hR0 l' hl') (Finsupp.ext fun p ↦ ?_)
    by_cases hp : p ∈ J
    · exact DFunLike.congr_fun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.1 (mt (@hsupp l hl p) hp),
        Finsupp.notMem_support_iff.1 (mt (@hsupp l' hl' p) hp)]
  set P : MvPolynomial J ℂ := ∑ l ∈ R, MvPolynomial.monomial (e l) (b l) with hP
  have hhom : P.IsHomogeneous m := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l hl ↦
      MvPolynomial.isHomogeneous_monomial _ ?_
    rw [← hRm l hl, ArithmeticFunction.cardFactors_eq_sum_factorization]
    change ∑ j ∈ (e l).support, e l j = ∑ p ∈ l.factorization.support, l.factorization p
    rw [he, Finsupp.support_subtypeDomain]
    exact Finset.sum_subtype_of_mem (fun p ↦ l.factorization p) fun p hp ↦ hsupp l hl hp
  have hcoeff : ∀ l ∈ R, P.coeff (e l) = b l := by
    intro l hl
    rw [hP, MvPolynomial.coeff_sum, sum_eq_single_of_mem l hl]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro l' hl' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hne (he_inj hl' hl h)]
  have hsub : P.support ⊆ R.image e := by
    intro d hd
    obtain ⟨l, hl, h⟩ := mem_biUnion.1 (MvPolynomial.support_sum hd)
    exact mem_image.2 ⟨l, hl, (mem_singleton.1 (MvPolynomial.support_monomial_subset h)).symm⟩
  have hsup : supNorm P ≤ M := by
    refine supNorm_le_of_forall_torus P fun z hz ↦ ?_
    have : MvPolynomial.eval z P = ∑ l ∈ R, b l * ∏ j : J, z j ^ l.factorization j := by
      rw [hP, map_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      rfl
    rw [this]
    exact hM z hz
  set q : ℝ := 2 * m / (m + 1) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; linarith
  have hq0 : q ≠ 0 := by positivity
  have hsum : ∑ d ∈ P.support, ‖P.coeff d‖ ^ q = ∑ l ∈ R, ‖b l‖ ^ q := by
    rw [sum_subset hsub fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.1 hd, norm_zero, Real.zero_rpow hq0],
      sum_image he_inj]
    exact sum_congr rfl fun l hl ↦ by rw [hcoeff l hl]
  have hBH := bohnenblustHille hm hhom
  rw [hsum, show ((m : ℝ) + 1) / (2 * m) = q⁻¹ by rw [hq, inv_div]] at hBH
  have hholder : ∑ l ∈ R, ‖b l‖ ≤
      (#R : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * (∑ l ∈ R, ‖b l‖ ^ q) ^ q⁻¹ := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow R (fun l ↦ ‖b l‖) hq1
    simp only [abs_norm] at h
    have h' := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 (zero_le_one.trans hq1))
    rwa [Real.rpow_rpow_inv (by positivity) hq0, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), show (q - 1) * q⁻¹ = ((m : ℝ) - 1) / (2 * m) by
        rw [hq]; field_simp; ring] at h'
  have hconst : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) ≤
      Real.exp 1 * √m * √2 ^ m := by
    have h1 : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 1 := by
      rcases hm.eq_or_lt with rfl | h
      · simp
      have h0 : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (1 : ℝ) < m := by exact_mod_cast h
        linarith
      have h3 : 1 + 1 / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
      refine (pow_le_pow_left₀ (by positivity) h3 _).trans_eq ?_
      rw [← Real.exp_natCast_mul, Nat.cast_sub hm, Nat.cast_one, mul_one_div_cancel h0.ne']
    have h2 : √2 ^ (m - 1) ≤ √2 ^ m :=
      pow_le_pow_right₀ (Real.one_le_sqrt.2 one_le_two) (Nat.sub_le _ _)
    gcongr
  have hM0 : 0 ≤ supNorm P := supNorm_nonneg P
  calc ∑ l ∈ R, ‖b l‖
      ≤ (#R : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * (∑ l ∈ R, ‖b l‖ ^ q) ^ q⁻¹ := hholder
    _ ≤ (#R : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * (Real.exp 1 * √m * √2 ^ m * M) := by
        gcongr
        exact hBH.trans (mul_le_mul hconst hsup hM0 (by positivity))
    _ = _ := by ring

/-- Theorem 1 and Hölder's inequality for the terms `n = k l` of a Dirichlet polynomial, with `k`
fixed with prime factors `≤ w`, and `l` with `m` prime factors, all `> w`; `D` is a bound for the
number of these `l ≤ N / k`. -/
theorem sum_norm_rough_le (a : ℕ → ℂ) {N w k m : ℕ} (hk : k ∈ Icc 1 N)
    (hkw : ∀ p ∈ k.primeFactors, p ≤ w) (hm : 1 ≤ m) {D : ℝ}
    (hD : ((#{l ∈ Icc 1 (N / k) | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p} : ℕ) : ℝ) ≤ D) :
    ∑ l ∈ Icc 1 (N / k) with (Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p), ‖a (k * l)‖ ≤
      Real.exp 1 * √m * √2 ^ m * D ^ (((m : ℝ) - 1) / (2 * m)) * dirichletSup a N := by
  classical
  set R := {l ∈ Icc 1 (N / k) | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p}
  set J := {p ∈ Nat.primesLE N | w < p}
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1
  have hR0 : ∀ l ∈ R, l ≠ 0 := fun l hl ↦
    Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (mem_filter.1 hl).1).1
  have hRJ : ∀ l ∈ R, l.primeFactors ⊆ J := by
    intro l hl p hp
    obtain ⟨hl1, -, hlw⟩ := mem_filter.1 hl
    refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨?_, Nat.prime_of_mem_primeFactors hp⟩, hlw p hp⟩
    exact (Nat.le_of_mem_primeFactors hp).trans ((mem_Icc.1 hl1).2.trans (Nat.div_le_self _ _))
  have hfac : ∀ l ∈ R, ∀ p ≤ w, l.factorization p = 0 := by
    intro l hl p hp
    refine Finsupp.notMem_support_iff.1 fun h ↦ ?_
    rw [Nat.support_factorization] at h
    exact ((mem_filter.1 hl).2.2 p h).not_ge hp
  -- the integers `k l` are those with given exponents at the primes `≤ w` and given `Ω`
  set g : ℕ → ℕ → ℕ := fun i n ↦ if i = 0 then Ω n else n.factorization i with hg
  have hfilter : {n ∈ Icc 1 N | ∀ i ∈ insert 0 (Nat.primesLE w),
      g i n = if i = 0 then Ω k + m else k.factorization i} = R.image (k * ·) := by
    ext n
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hn, h⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hn).1
      have hp : ∀ p, p.Prime → p ≤ w → n.factorization p = k.factorization p := by
        intro p hp hpw
        have := h p (mem_insert_of_mem (Nat.mem_primesLE.2 ⟨hpw, hp⟩))
        simpa [hg, hp.ne_zero] using this
      have hkn : k ∣ n := by
        refine (Nat.factorization_le_iff_dvd hk0 hn0).1 fun p ↦ ?_
        by_cases hpk : p ∈ k.primeFactors
        · exact (hp p (Nat.prime_of_mem_primeFactors hpk) (hkw p hpk)).ge
        · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpk
          rw [hpk]; exact Nat.zero_le _
      obtain ⟨l, rfl⟩ := hkn
      have hl0 : l ≠ 0 := right_ne_zero_of_mul hn0
      have hΩ : Ω l = m := by
        have := h 0 (mem_insert_self _ _)
        simp only [hg, ite_true] at this
        rw [ArithmeticFunction.cardFactors_mul hk0 hl0] at this
        omega
      refine ⟨l, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hl0, ?_⟩, hΩ, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk0)).2 (mul_comm k l ▸ (mem_Icc.1 hn).2)
      · intro p hpl
        by_contra hpw
        have hpp := Nat.prime_of_mem_primeFactors hpl
        have h1 := hp p hpp (not_lt.1 hpw)
        rw [Nat.factorization_mul hk0 hl0, Finsupp.add_apply] at h1
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpl
        omega
    · rintro ⟨l, hl, rfl⟩
      have hl0 := hR0 l hl
      obtain ⟨hl1, hΩ, -⟩ := mem_filter.1 hl
      refine ⟨mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk0 hl0), ?_⟩, fun i hi ↦ ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk0)).1 (mem_Icc.1 hl1).2
      rcases mem_insert.1 hi with rfl | hi
      · simp only [hg, ite_true]
        rw [ArithmeticFunction.cardFactors_mul hk0 hl0, hΩ]
      · obtain ⟨hiw, hip⟩ := Nat.mem_primesLE.1 hi
        simp only [hg, ite_eq_right hip.ne_zero]
        rw [Nat.factorization_mul hk0 hl0, Finsupp.add_apply, hfac l hl i hiw, add_zero]
  have hgadd : ∀ i ∈ insert 0 (Nat.primesLE w), ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      g i (a * b) = g i a + g i b := by
    intro i _ x y hx hy
    simp only [hg]
    split
    · exact ArithmeticFunction.cardFactors_mul hx hy
    · rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hM : ∀ z : J → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖∑ l ∈ R, a (k * l) * ∏ j : J, z j ^ l.factorization j‖ ≤ dirichletSup a N := by
    intro z hz
    set u : ℕ → ℂ := fun p ↦ if h : p ∈ J then z ⟨p, h⟩ else 1 with hu
    obtain ⟨χ, hχp, hχ⟩ := exists_monoidWithZeroHom_apply_prime u
    have hu1 : ∀ p, p.Prime → ‖χ p‖ ≤ 1 := by
      intro p hp
      rw [hχp p hp, hu]
      dsimp only
      split
      · exact (hz _).le
      · exact norm_one.le
    have hχk : χ k = 1 := by
      rw [hχ k hk0]
      refine prod_eq_one fun p hp ↦ ?_
      have hpJ : p ∉ J := fun h ↦ (mem_filter.1 h).2.not_ge (hkw p (by simpa using hp))
      simp only [hu, dite_eq_right hpJ, one_pow]
    have hχl : ∀ l ∈ R, χ l = ∏ j : J, z j ^ l.factorization j := by
      intro l hl
      have h : l.factorization.support ⊆ J := by
        rw [Nat.support_factorization]; exact hRJ l hl
      rw [hχ l (hR0 l hl), Finsupp.prod_of_support_subset _ h _ fun _ _ ↦ pow_zero _,
        ← prod_coe_sort J]
      exact prod_congr rfl fun j _ ↦ by simp only [hu, dite_eq_left j.property, Subtype.coe_eta]
    have h := norm_sum_filter_forall_mul_le_dirichletSup (insert 0 (Nat.primesLE w)) a N g hgadd
      (fun i ↦ if i = 0 then Ω k + m else k.factorization i) χ hu1
    rw [hfilter, sum_image fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero hk0) hxy] at h
    refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun l hl ↦ ?_)) h
    rw [map_mul, hχk, one_mul, hχl l hl]
  refine (sum_norm_le_of_supNorm_le hm (fun l ↦ a (k * l)) hR0
    (fun l hl ↦ (mem_filter.1 hl).2.1) hRJ hM).trans ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := dirichletSup_nonneg a N
  gcongr

/-- Every `n ≠ 0` is a product `n = k l`, `k` with prime factors `≤ w` and `l` with prime factors
`> w`. -/
private theorem exists_eq_mul_smooth_rough {n : ℕ} (hn : n ≠ 0) (w : ℕ) :
    ∃ k l, n = k * l ∧ (∀ p ∈ k.primeFactors, p ≤ w) ∧ ∀ p ∈ l.primeFactors, w < p := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact ⟨1, 1, by simp⟩
  | prime p hp =>
    rcases le_or_gt p w with h | h
    · exact ⟨p, 1, by simp, by simp [hp.primeFactors, h], by simp⟩
    · exact ⟨1, p, by simp, by simp, by simp [hp.primeFactors, h]⟩
  | mul a b ha hb =>
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.1 hn
    obtain ⟨k, l, rfl, h1, h2⟩ := ha ha0
    obtain ⟨k', l', rfl, h3, h4⟩ := hb hb0
    obtain ⟨hk, hl⟩ := mul_ne_zero_iff.1 ha0
    obtain ⟨hk', hl'⟩ := mul_ne_zero_iff.1 hb0
    refine ⟨k * k', l * l', by ring, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hk hk']
      intro p hp
      rcases mem_union.1 hp with h | h
      exacts [h1 p h, h3 p h]
    · rw [Nat.primeFactors_mul hl hl']
      intro p hp
      rcases mem_union.1 hp with h | h
      exacts [h2 p h, h4 p h]

/-- `2 ^ Ω(n) ≤ n`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ Ω n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  refine (List.pow_length_le_prod _ _ fun p hp ↦
    (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq (Nat.prod_primeFactorsList hn)

/-- Splitting `n = k l` into small and large primes: a bound `T` for every block, with `k` and
`m = Ω(l)` fixed, gives a bound for the whole sum. -/
private theorem sum_norm_le_of_blocks (a : ℕ → ℂ) (N w : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ k ∈ Icc 1 N, (∀ p ∈ k.primeFactors, p ≤ w) → ∀ m,
      ∑ l ∈ Icc 1 (N / k) with (Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p), ‖a (k * l)‖ ≤ T) :
    ∑ n ∈ Icc 1 N, ‖a n‖ ≤ ((1 + Nat.log 2 N : ℕ) : ℝ) ^ (w + 1) * T := by
  classical
  set K := {k ∈ Icc 1 N | ∀ p ∈ k.primeFactors, p ≤ w}
  set M := 1 + Nat.log 2 N
  set R : ℕ → ℕ → Finset ℕ := fun k m ↦
    {l ∈ Icc 1 (N / k) | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p}
  have hsub : Icc 1 N ⊆ ((K ×ˢ range M).sigma fun x ↦ R x.1 x.2).image
      fun y ↦ y.1.1 * y.2 := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.1 hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn1
    obtain ⟨k, l, rfl, hk, hl⟩ := exists_eq_mul_smooth_rough hn0 w
    obtain ⟨hk0, hl0⟩ := mul_ne_zero_iff.1 hn0
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl0
    have hkN : k ≤ N := (Nat.le_mul_of_pos_right k hl1).trans hnN
    have hlk : l ≤ N / k := (Nat.le_div_iff_mul_le hk1).2 (mul_comm k l ▸ hnN)
    have hΩ : Ω l < M := by
      have : Ω l ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two
        ((two_pow_cardFactors_le hl0).trans (hlk.trans (Nat.div_le_self _ _)))
      omega
    refine mem_image.2 ⟨⟨(k, Ω l), l⟩, mem_sigma.2 ⟨mem_product.2 ⟨?_, mem_range.2 hΩ⟩, ?_⟩, rfl⟩
    · exact mem_filter.2 ⟨mem_Icc.2 ⟨hk1, hkN⟩, hk⟩
    · exact mem_filter.2 ⟨mem_Icc.2 ⟨hl1, hlk⟩, rfl, hl⟩
  have hK : (#K : ℝ) ≤ (M : ℝ) ^ w := by exact_mod_cast card_smooth_le N w
  calc ∑ n ∈ Icc 1 N, ‖a n‖
      ≤ ∑ y ∈ (K ×ˢ range M).sigma fun x ↦ R x.1 x.2, ‖a (y.1.1 * y.2)‖ :=
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
          (sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ∑ x ∈ K ×ˢ range M, ∑ l ∈ R x.1 x.2, ‖a (x.1 * l)‖ := sum_sigma _ _ _
    _ ≤ ∑ _x ∈ K ×ˢ range M, T := by
        refine sum_le_sum fun x hx ↦ ?_
        obtain ⟨hk, -⟩ := mem_product.1 hx
        exact h x.1 (mem_filter.1 hk).1 (mem_filter.1 hk).2 x.2
    _ = (#K : ℝ) * M * T := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (M : ℝ) ^ (w + 1) * T := by
        rw [pow_succ]
        gcongr

/-- The exponent in the upper estimate is at most `ℓ/2 - √α √(ℓ u) + u + 1 + s`, where `ℓ = log N`,
`u = log ℓ`, `α = 1/2 - 3η`, `λ = log (w/2)` and `s = w ∑_{p ≤ N} 1/p`. -/
private theorem upper_exponent_le {ℓ u η lam s : ℝ} {m : ℕ} (hm : 1 ≤ m) (hℓ : 0 ≤ ℓ)
    (hu : 0 ≤ u) (hη : η ≤ 1 / 6) (hs : 0 ≤ s) (hηu : 2 ≤ η * u)
    (hlam : (1 / 2 - 2 * η) * u ≤ lam) (hlam' : lam ≤ 2 * u) :
    1 + m + ((m : ℝ) - 1) / (2 * m) * (ℓ - m * lam + s) ≤
      ℓ / 2 - √(1 / 2 - 3 * η) * √(ℓ * u) + u + 1 + s := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set α := 1 / 2 - 3 * η with hα
  have hα0 : 0 ≤ α := by linarith
  have hgm : √α * √(ℓ * u) ≤ ℓ / (2 * m) + m * α * u / 2 := by
    rw [← Real.sqrt_mul hα0]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : ℓ / (2 * m) * (m * α * u / 2) = α * (ℓ * u) / 4 := by
      field_simp
      ring
    nlinarith [sq_nonneg (ℓ / (2 * m) - m * α * u / 2)]
  have hsplit : ((m : ℝ) - 1) / (2 * m) * (ℓ - m * lam + s) =
      ℓ / 2 - ℓ / (2 * m) - (m - 1) * lam / 2 + ((m : ℝ) - 1) / (2 * m) * s := by
    field_simp
  have hs' : ((m : ℝ) - 1) / (2 * m) * s ≤ s :=
    mul_le_of_le_one_left hs ((div_le_one (by positivity)).2 (by linarith))
  have h1 : (m : ℝ) * (α * u + 2) ≤ m * lam := by
    gcongr
    refine le_trans ?_ hlam
    rw [hα]
    nlinarith
  linarith

/-- The bounds for `log (w/2)` when `w = ⌊ℓ ^ (1/2 - η)⌋`. -/
private theorem log_floor_rpow_half {ℓ η : ℝ} (hℓ : 1 ≤ ℓ)
    (hηu : 2 ≤ η * Real.log ℓ) (h2 : 2 ≤ ℓ ^ (1 / 2 - η)) :
    (1 / 2 - 2 * η) * Real.log ℓ ≤ Real.log (⌊ℓ ^ (1 / 2 - η)⌋₊ / 2) ∧
      Real.log (⌊ℓ ^ (1 / 2 - η)⌋₊ / 2) ≤ 2 * Real.log ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hu : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  set x := ℓ ^ (1 / 2 - η)
  have hlx : Real.log x = (1 / 2 - η) * Real.log ℓ := Real.log_rpow hℓ0 _
  have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
  have h4 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hw : x / 4 ≤ ⌊x⌋₊ / 2 := by
    have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.2 (by linarith)
    linarith
  have hlog4 : Real.log 4 ≤ η * Real.log ℓ := by
    refine le_trans ?_ hηu
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  constructor
  · refine le_trans ?_ (Real.log_le_log (by positivity) hw)
    rw [Real.log_div (by positivity) (by norm_num), hlx]
    linarith
  · refine (Real.log_le_log (lt_of_lt_of_le (by positivity) hw)
      (show (⌊x⌋₊ : ℝ) / 2 ≤ x by linarith)).trans ?_
    rw [hlx]
    nlinarith

/-- The error terms in the upper estimate are `o(√(ℓ u))`: here `β = 1/2 - η`, `W` is `w`, `S` is
the sum over the primes and `M = 1 + log₂ N`. -/
private theorem upper_error_le {ℓ u η C ε W S M : ℝ} (hℓ : 3 ≤ ℓ) (hu : u = Real.log ℓ)
    (hu1 : 1 ≤ u) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hη : η ≤ 1 / 2) (hW0 : 0 ≤ W)
    (hW : W ≤ ℓ ^ (1 / 2 - η)) (hS : S ≤ C * (1 + u)) (hM0 : 1 ≤ M) (hM : M ≤ ℓ ^ 2)
    (huη : u ≤ (ε / (2 * (6 + 2 * C))) ^ 2 * ℓ ^ (2 * η)) :
    (W + 1) * Real.log M + u + 1 + W * S ≤ ε / 2 * √(ℓ * u) := by
  have hℓ0 : 0 < ℓ := by linarith
  set β := ℓ ^ (1 / 2 - η) with hβ
  have hβ1 : 1 ≤ β := Real.one_le_rpow (by linarith) (by linarith)
  have hlogM : Real.log M ≤ 2 * u := by
    refine (Real.log_le_log (by linarith) hM).trans_eq ?_
    rw [Real.log_pow, hu]
    norm_num
  have h1 : (W + 1) * Real.log M ≤ (β + β) * (2 * u) := by
    have := Real.log_nonneg hM0
    gcongr
  have h2 : W * S ≤ β * (C * (2 * u)) := by
    refine (mul_le_mul_of_nonneg_left (hS.trans ?_) hW0).trans
      (mul_le_mul_of_nonneg_right hW (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have h3 : u + 1 ≤ β * (2 * u) := le_trans (by linarith)
    (le_mul_of_one_le_left (by linarith) hβ1)
  have h4 : (6 + 2 * C) * √u ≤ ε / 2 * ℓ ^ η := by
    have h := Real.sqrt_le_sqrt huη
    have h' : √(ℓ ^ (2 * η)) = ℓ ^ η := by
      rw [mul_comm, Real.rpow_mul hℓ0.le, Real.rpow_two, Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), h'] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  have h5 : β * ℓ ^ η = √ℓ := by
    rw [hβ, ← Real.rpow_add hℓ0, Real.sqrt_eq_rpow]
    ring_nf
  calc (W + 1) * Real.log M + u + 1 + W * S ≤ β * ((6 + 2 * C) * u) := by linarith
    _ = β * ((6 + 2 * C) * √u) * √u := by
        rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (by linarith)]
    _ ≤ β * (ε / 2 * ℓ ^ η) * √u := by gcongr
    _ = ε / 2 * √(ℓ * u) := by
        rw [Real.sqrt_mul hℓ0.le, ← h5]
        ring

/-- The facts on `ℓ = log N` that hold for `N` large in the upper estimate. -/
private theorem eventually_upper_facts {η c : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (hc : 0 < c) :
    ∀ᶠ ℓ : ℝ in atTop, 3 ≤ ℓ ∧ 1 ≤ Real.log ℓ ∧ 2 ≤ η * Real.log ℓ ∧
      Real.log ℓ ≤ ℓ / 4 ∧ 2 ≤ ℓ ^ (1 / 2 - η) ∧ Real.log ℓ ≤ c * ℓ ^ (2 * η) := by
  have h1 : ∀ᶠ ℓ : ℝ in atTop, Real.log ℓ ≤ ℓ / 4 := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop 0] with ℓ h h0
    rw [id, Real.norm_of_nonneg h0] at h
    exact (Real.le_norm_self _).trans (h.trans_eq (by ring))
  have h2 : ∀ᶠ ℓ : ℝ in atTop, Real.log ℓ ≤ c * ℓ ^ (2 * η) := by
    filter_upwards [(isLittleO_log_rpow_atTop (show 0 < 2 * η by positivity)).bound hc,
      eventually_ge_atTop 0] with ℓ h h0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at h
    exact (Real.le_norm_self _).trans h
  filter_upwards [eventually_ge_atTop 3, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 / η), h1,
    (tendsto_rpow_atTop (show 0 < 1 / 2 - η by linarith)).eventually_ge_atTop 2, h2]
    with ℓ a b c d e f
  exact ⟨a, b, (div_le_iff₀' hη).1 c, d, e, f⟩

/-- **Theorem 3, upper estimate**: for every `ε > 0`,
`S(N) ≤ √N exp((-1/√2 + ε) √(log N log log N))` for `N` large. -/
theorem eventually_dirichletSidon_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      dirichletSidon N ≤ √N * Real.exp ((-(1 / √2) + ε) * logScale N) := by
  classical
  -- it is enough to treat small `ε`
  wlog hε1 : ε ≤ 1 generalizing ε
  · filter_upwards [this one_pos le_rfl] with N hN
    refine hN.trans ?_
    have : 0 ≤ logScale N := Real.sqrt_nonneg _
    gcongr
    exact (not_le.1 hε1).le
  obtain ⟨C, hC, hprimes⟩ := exists_sum_primes_one_div_le
  set η := ε ^ 2 / 12 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 12 := by
    have := pow_le_one₀ (n := 2) hε.le hε1
    rw [hη]
    linarith
  have hα : 1 / √2 - ε / 2 ≤ √(1 / 2 - 3 * η) := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h3 : ε / 2 ≤ ε * (1 / √2) := by
      rw [div_eq_mul_one_div ε 2]
      gcongr
    have h4 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hc : 0 < (ε / (2 * (6 + 2 * C))) ^ 2 := by positivity
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_upper_facts hη0 (by linarith) hc), eventually_ge_atTop 3] with N hN hN3
  obtain ⟨hℓ3, hu1, hηu, huℓ, hβ2, huη⟩ := hN
  simp only [Function.comp] at hℓ3 hu1 hηu huℓ hβ2 huη
  have hN0 : (0 : ℝ) < N := by exact_mod_cast show 0 < N by omega
  set ℓ := Real.log N with hℓ
  set u := Real.log ℓ with hu
  set w := ⌊ℓ ^ (1 / 2 - η)⌋₊
  set S := ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)
  set α := 1 / 2 - 3 * η with hαdef
  have hL : logScale N = √(ℓ * u) := rfl
  have hS0 : 0 ≤ S := sum_nonneg fun p _ ↦ by positivity
  have hw1 : 1 ≤ w := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
  obtain ⟨hlam, hlam'⟩ := log_floor_rpow_half (by linarith : 1 ≤ ℓ) hηu hβ2
  set B := Real.exp (ℓ / 2 - √α * √(ℓ * u) + u + 1 + w * S) with hB
  have hB1 : 1 ≤ B := by
    refine Real.one_le_exp ?_
    have h1 : √α ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h2 : √(ℓ * u) ≤ ℓ / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by
      nlinarith [mul_le_mul_of_nonneg_left huℓ (show 0 ≤ ℓ by linarith)]⟩
    have h3 : √α * √(ℓ * u) ≤ ℓ / 2 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1).trans h2
    have : 0 ≤ (w : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS0
    linarith
  set M := 1 + Nat.log 2 N with hM
  have hMℓ : (M : ℝ) ≤ ℓ ^ 2 := by
    have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ ℓ := by
      have h : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have := Real.log_le_log (by positivity) h
      rwa [Real.log_pow] at this
    have h2 := Real.log_two_gt_d9
    have h3 : (Nat.log 2 N : ℝ) * 0.69 ≤ ℓ :=
      le_trans (by gcongr; linarith) h1
    rw [hM]
    push_cast
    nlinarith
  have hbound : ∀ a : ℕ → ℂ, ∑ n ∈ Icc 1 N, ‖a n‖ ≤ (M : ℝ) ^ (w + 1) * B * dirichletSup a N := by
    intro a
    have hQ := dirichletSup_nonneg a N
    rw [mul_assoc]
    refine sum_norm_le_of_blocks a N w (by positivity) fun k hk hkw m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : {l ∈ Icc 1 (N / k) | Ω l = 0 ∧ ∀ p ∈ l.primeFactors, w < p} ⊆ {1} := by
        intro l hl
        obtain ⟨hl1, h0, -⟩ := mem_filter.1 hl
        rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.1 h0 with rfl | rfl
        · simp at hl1
        · exact mem_singleton_self _
      refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ norm_nonneg _).trans ?_
      rw [sum_singleton, mul_one]
      exact (norm_coeff_le_dirichletSup a hk).trans (le_mul_of_one_le_left hQ hB1)
    set D := Real.exp (ℓ - m * Real.log (w / 2) + w * S) with hD
    have hcard : ((#{l ∈ Icc 1 (N / k) | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p} : ℕ) : ℝ) ≤ D := by
      have h := card_rough_le hw0 (N / k) m
      simp only [Nat.cast_lt] at h
      refine h.trans ?_
      have hDeq : D = (N : ℝ) * (2 / w) ^ m * Real.exp (w * S) := by
        have h2 : (2 / (w : ℝ)) ^ m = Real.exp (-(m * Real.log (w / 2))) := by
          rw [← mul_neg, ← Real.log_inv, inv_div, Real.exp_natCast_mul,
            Real.exp_log (by positivity)]
        rw [hD, h2, sub_eq_add_neg, Real.exp_add, Real.exp_add, hℓ, Real.exp_log hN0]
      rw [hDeq]
      have h3 : ((N / k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N k
      have h4 : ∑ p ∈ Nat.primesLE (N / k), 1 / (p : ℝ) ≤ S :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Nat.mem_primesLE.1 hp
          exact Nat.mem_primesLE.2 ⟨hp1.trans (Nat.div_le_self _ _), hp2⟩)
          fun _ _ _ ↦ by positivity
      gcongr
    refine (sum_norm_rough_le a hk hkw hm hcard).trans (mul_le_mul_of_nonneg_right ?_ hQ)
    have h1 : √(m : ℝ) * √2 ^ m ≤ Real.exp m := by
      have h2 : √(m : ℝ) ≤ Real.exp (m / 2) := by
        rw [Real.exp_half]
        exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (m : ℝ)])
      have h3 : √(2 : ℝ) ≤ Real.exp (1 / 2) := by
        rw [Real.exp_half]
        exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (1 : ℝ)])
      refine (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h3 m) (by positivity)
        (by positivity)).trans_eq ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      ring_nf
    have h4 : D ^ (((m : ℝ) - 1) / (2 * m)) = Real.exp (((m : ℝ) - 1) / (2 * m) *
        (ℓ - m * Real.log (w / 2) + w * S)) := by
      rw [hD, ← Real.exp_mul, mul_comm]
    rw [h4, mul_assoc (Real.exp 1), hB]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    exact upper_exponent_le hm (by linarith) (by linarith) (by linarith) (by positivity) hηu
      hlam hlam'
  have hM0 : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  refine ((isLeast_dirichletSidon N).2 ⟨by positivity, hbound⟩).trans ?_
  have herr := upper_error_le (η := η) (ε := ε) (C := C) (W := w) (S := S) (M := M) hℓ3 hu hu1
    hC.le hε.le (by linarith) (by positivity) (Nat.floor_le (by positivity))
    (hprimes N hN3) (by exact_mod_cast show 1 ≤ M by omega) hMℓ huη
  have hsqrt : √(N : ℝ) = Real.exp (ℓ / 2) := by
    rw [Real.exp_half, hℓ, Real.exp_log hN0]
  have hpow : (M : ℝ) ^ (w + 1) = Real.exp (((w : ℝ) + 1) * Real.log M) := by
    rw [← Nat.cast_add_one, Real.exp_natCast_mul, Real.exp_log hM0]
  rw [hsqrt, hpow, hB, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hL]
  have h5 := mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg (ℓ * u))
  linarith

end BohnenblustHille
