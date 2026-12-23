/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polydisc
public import TauCeti.Analysis.Fourier.Kronecker

/-!
# Bohr's correspondence

Following Bohr, `n^{-s}` is a monomial in the variables `p^{-s}`, `p` prime. Instead of polynomials
in these variables we use the completely multiplicative functions `χ : ℕ →*₀ ℂ`, which are given by
their values at the primes. The sup norm of a Dirichlet polynomial on the imaginary axis is its
sup norm for all the `χ` with `|χ(p)| ≤ 1` (Kronecker's theorem and the maximum principle). This
gives the bounds for its parts defined by completely additive functions and for its coefficients,
and the attainment of the Sidon constant `S(N)`. This is the step "following Bohr, we set
`z_j = p_j^{-s}`" of the proof of Theorem 3 of the paper.
-/

open Finset

@[expose] public noncomputable section

namespace BohnenblustHille

/-- A function which is multiplicative on the nonzero integers, with the value at `0` replaced by
`0`, is completely multiplicative. -/
private lemma exists_hom_of_forall_ne_zero (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hf : ∀ m n, m ≠ 0 → n ≠ 0 → f (m * n) = f m * f n) :
    ∃ χ : ℕ →*₀ ℂ, ∀ n : ℕ, n ≠ 0 → χ n = f n := by
  refine ⟨{ toFun := fun n ↦ if n = 0 then 0 else f n
            map_zero' := by simp
            map_one' := by simp [h1]
            map_mul' := fun m n ↦ ?_ }, fun n hn ↦ ite_eq_right hn⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [mul_eq_zero, hm, hn, or_self, ite_false, hf m n hm hn]

/-- The completely multiplicative function with given values at the primes. -/
theorem exists_monoidWithZeroHom_apply_prime (u : ℕ → ℂ) :
    ∃ χ : ℕ →*₀ ℂ, (∀ p, p.Prime → χ p = u p) ∧
      ∀ n, n ≠ 0 → χ n = n.factorization.prod fun p k ↦ u p ^ k := by
  obtain ⟨χ, hχ⟩ := exists_hom_of_forall_ne_zero
    (fun n ↦ n.factorization.prod fun p k ↦ u p ^ k) (by simp) fun m n hm hn ↦ by
      rw [Nat.factorization_mul hm hn,
        Finsupp.prod_add_index' (by simp) (by intros; exact pow_add _ _ _)]
  refine ⟨χ, fun p hp ↦ ?_, hχ⟩
  rw [hχ p hp.ne_zero, hp.factorization, Finsupp.prod_single_index (by simp), pow_one]

/-- The values of a Dirichlet polynomial on the imaginary axis are bounded. -/
theorem bddAbove_range_norm_dirichletPoly (a : ℕ → ℂ) (N : ℕ) :
    BddAbove (Set.range fun t : ℝ ↦ ‖dirichletPoly a N (t * Complex.I)‖) := by
  refine ⟨∑ n ∈ Icc 1 N, ‖a n‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (mem_Icc.1 hn).1]
  simp

/-- `|Q(it)| ≤ ‖Q‖_∞` for every real `t`. -/
theorem norm_dirichletPoly_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖dirichletPoly a N (t * Complex.I)‖ ≤ dirichletSup a N :=
  le_ciSup (bddAbove_range_norm_dirichletPoly a N) t

/-- The norm `‖Q‖_∞` is nonnegative. -/
theorem dirichletSup_nonneg (a : ℕ → ℂ) (N : ℕ) : 0 ≤ dirichletSup a N :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- `n ↦ n^{-s}`, with value `0` at `0` (also for `s = 0`). -/
private lemma exists_cpow_hom (s : ℂ) : ∃ χ : ℕ →*₀ ℂ, ∀ n : ℕ, n ≠ 0 → χ n = (n : ℂ) ^ (-s) :=
  exists_hom_of_forall_ne_zero _ (by simp) fun m n _ _ ↦ by
    rw [Nat.cast_mul, Complex.natCast_mul_cpow]

/-- The Dirichlet polynomial at `s` is the sum with the completely multiplicative `n ↦ n^{-s}`. -/
private lemma dirichletPoly_eq_sum_mul (a : ℕ → ℂ) (N : ℕ) {s : ℂ} {χ : ℕ →*₀ ℂ}
    (hχ : ∀ n : ℕ, n ≠ 0 → χ n = (n : ℂ) ^ (-s)) :
    dirichletPoly a N s = ∑ n ∈ Icc 1 N, a n * χ n :=
  sum_congr rfl fun n hn ↦ by rw [hχ n (by rw [mem_Icc] at hn; omega)]

/-- A completely multiplicative function at `n ≤ N` is a monomial in its values at the primes. -/
private lemma apply_eq_prod_primesLE (N : ℕ) (χ : ℕ →*₀ ℂ) {n : ℕ} (hn : n ∈ Icc 1 N) :
    χ n = ∏ p : Nat.primesLE N, χ (p : ℕ) ^ n.factorization p := by
  rw [mem_Icc] at hn
  have h0 : n ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self h0]
  rw [Finsupp.prod, map_prod, prod_coe_sort (Nat.primesLE N) fun p ↦ χ p ^ n.factorization p]
  simp only [map_pow]
  refine prod_subset (fun p hp ↦ ?_) fun p _ hp ↦ ?_
  · rw [Nat.support_factorization] at hp
    exact Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hp).trans hn.2,
      Nat.prime_of_mem_primeFactors hp⟩
  · rw [Finsupp.notMem_support_iff.1 hp, pow_zero]

/-- The logarithms of distinct primes are linearly independent over `ℤ`, in the form needed for
Kronecker's theorem. -/
private lemma eq_zero_of_sum_mul_log_prime_eq_zero (J : Finset ℕ)
    (hJ : ∀ p ∈ J, p.Prime) (k : J → ℤ)
    (h : ∑ p : J, (k p : ℝ) * (-Real.log (p : ℕ) / (2 * Real.pi)) = 0) : k = 0 := by
  have h0 : ∑ p : J, (k p : ℝ) * Real.log (p : ℕ) = 0 := by
    have : ∑ p : J, (k p : ℝ) * (-Real.log (p : ℕ) / (2 * Real.pi)) =
        -(1 / (2 * Real.pi)) * ∑ p : J, (k p : ℝ) * Real.log (p : ℕ) := by
      rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring
    rw [this] at h
    exact (mul_eq_zero.1 h).resolve_left (by have := Real.pi_pos; simp [this.ne'])
  have hpos : ∀ p : J, 0 < ((p : ℕ) : ℝ) := fun p ↦ by exact_mod_cast (hJ p p.property).pos
  have h1 : ∏ p : J, (p : ℕ) ^ (k p).toNat = ∏ p : J, (p : ℕ) ^ (-k p).toNat := by
    have : Real.log (∏ p : J, ((p : ℕ) : ℝ) ^ (k p).toNat) =
        Real.log (∏ p : J, ((p : ℕ) : ℝ) ^ (-k p).toNat) := by
      rw [Real.log_prod (fun p _ ↦ (pow_pos (hpos p) _).ne'),
        Real.log_prod (fun p _ ↦ (pow_pos (hpos p) _).ne'), ← sub_eq_zero, ← sum_sub_distrib,
        ← h0]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Real.log_pow, Real.log_pow, ← sub_mul]
      congr 1
      exact_mod_cast Int.toNat_sub_toNat_neg (k p)
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (prod_pos fun p _ ↦ pow_pos (hpos p) _))
      (Set.mem_Ioi.2 (prod_pos fun p _ ↦ pow_pos (hpos p) _)) this
    exact_mod_cast this
  have h2 : ∀ (a : J → ℕ) (q : J), (∏ p : J, (p : ℕ) ^ a p).factorization q = a q := by
    intro a q
    rw [Nat.factorization_prod_apply (fun p _ ↦ pow_ne_zero _ (hJ _ p.property).ne_zero),
      sum_eq_single q]
    · rw [(hJ q q.property).factorization_pow]; simp
    · intro p _ hpq
      rw [(hJ p p.property).factorization_pow]
      exact Finsupp.single_eq_of_ne fun h ↦ hpq (Subtype.ext h.symm)
    · simp
  funext q
  have h3 := h2 (fun p ↦ (k p).toNat) q
  rw [h1, h2] at h3
  simp only [Pi.zero_apply]
  omega

/-- The polynomial `∑_{n ≤ N} a_n ∏_{p ≤ N} z_p^{v_p(n)}` in the variables `z_p`, `p ≤ N` prime:
Bohr's lift of the Dirichlet polynomial. -/
private def bohrPoly (a : ℕ → ℂ) (N : ℕ) : MvPolynomial (Nat.primesLE N) ℂ :=
  ∑ n ∈ Icc 1 N, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun p : Nat.primesLE N ↦ n.factorization p) (a n)

/-- The value of Bohr's lift at `(χ(p))_p` is `∑_{n ≤ N} a_n χ(n)`. -/
private lemma eval_bohrPoly (a : ℕ → ℂ) (N : ℕ) (χ : ℕ →*₀ ℂ) :
    MvPolynomial.eval (fun p : Nat.primesLE N ↦ χ p) (bohrPoly a N) =
      ∑ n ∈ Icc 1 N, a n * χ n := by
  simp only [bohrPoly, map_sum, MvPolynomial.eval_monomial]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [apply_eq_prod_primesLE N χ hn, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

/-- On the torus, Bohr's lift is bounded by `‖Q‖_∞`: by Kronecker's theorem the points
`(p^{-it})_p` are dense. -/
private lemma norm_eval_bohrPoly_le (a : ℕ → ℂ) (N : ℕ) {z : Nat.primesLE N → ℂ}
    (hz : ∀ p, ‖z p‖ = 1) : ‖MvPolynomial.eval z (bohrPoly a N)‖ ≤ dirichletSup a N := by
  have hJ : ∀ p : Nat.primesLE N, (p : ℕ).Prime := fun p ↦ (Nat.mem_primesLE.1 p.property).2
  set P := bohrPoly a N with hP
  -- the points of the line
  have hline : ∀ t : ℝ, ‖MvPolynomial.eval (torusPoint fun p : Nat.primesLE N ↦
      ((0 + -Real.log (p : ℕ) / (2 * Real.pi) * t : ℝ) : AddCircle (1 : ℝ))) P‖ ≤
      dirichletSup a N := by
    intro t
    obtain ⟨χt, hχt⟩ := exists_cpow_hom (t * Complex.I)
    have e : (torusPoint fun p : Nat.primesLE N ↦
        ((0 + -Real.log (p : ℕ) / (2 * Real.pi) * t : ℝ) : AddCircle (1 : ℝ))) =
        fun p : Nat.primesLE N ↦ χt p := by
      funext p
      rw [hχt _ (hJ p).ne_zero, torusPoint, AddCircle.toCircle_apply_mk, Circle.coe_exp,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast (hJ p).ne_zero), ← Complex.natCast_log]
      congr 1
      have := Real.pi_pos
      push_cast; field_simp; ring
    rw [e, hP, eval_bohrPoly, ← dirichletPoly_eq_sum_mul a N hχt]
    exact norm_dirichletPoly_le_dirichletSup a N t
  have hd := (TauCeti.AddCircle.denseRange_coe_add_mul_iff (p := (1 : ℝ)) one_ne_zero
    (fun _ : Nat.primesLE N ↦ 0) fun p ↦ -Real.log (p : ℕ) / (2 * Real.pi)).2 (
      eq_zero_of_sum_mul_log_prime_eq_zero _ (fun _ hp ↦ (Nat.mem_primesLE.1 hp).2))
  have hcont : Continuous fun x : UnitAddTorus (Nat.primesLE N) ↦
      ‖MvPolynomial.eval (torusPoint x) P‖ :=
    ((MvPolynomial.continuous_eval P).comp continuous_torusPoint).norm
  have hall : ∀ x : UnitAddTorus (Nat.primesLE N), ‖MvPolynomial.eval (torusPoint x) P‖ ≤
      dirichletSup a N := fun x ↦
    hd.induction_on (p := fun x ↦ ‖MvPolynomial.eval (torusPoint x) P‖ ≤ dirichletSup a N) x
      (isClosed_le hcont continuous_const) hline
  have hsurj : ∀ p, ∃ x : UnitAddCircle, (x.toCircle : ℂ) = z p := fun p ↦ by
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
      ⟨z p, mem_sphere_zero_iff_norm.2 (hz p)⟩
    exact ⟨x, by rw [← AddCircle.homeomorphCircle_apply one_ne_zero, hx]⟩
  choose x hx using hsurj
  have := hall x
  rwa [show torusPoint x = z from funext hx] at this

/-- **Bohr's correspondence**: `|∑_{n ≤ N} a_n χ(n)| ≤ sup_t |∑_{n ≤ N} a_n n^{-it}|` for every
completely multiplicative `χ` with `|χ(p)| ≤ 1`. -/
theorem norm_sum_mul_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (χ : ℕ →*₀ ℂ)
    (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N, a n * χ n‖ ≤ dirichletSup a N := by
  rw [← eval_bohrPoly]
  exact (norm_eval_le_supNorm (bohrPoly a N) fun p ↦ hχ p (Nat.mem_primesLE.1 p.property).2).trans
    (supNorm_le_of_forall_torus (bohrPoly a N) fun _ ↦ norm_eval_bohrPoly_le a N)

/-- A Dirichlet polynomial is bounded in the right half-plane by its norm on the imaginary axis. -/
theorem norm_dirichletPoly_le_of_re_nonneg (a : ℕ → ℂ) (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖dirichletPoly a N s‖ ≤ dirichletSup a N := by
  obtain ⟨χ, hχ⟩ := exists_cpow_hom s
  rw [dirichletPoly_eq_sum_mul a N hχ]
  refine norm_sum_mul_le_dirichletSup a N χ fun p hp ↦ ?_
  rw [hχ p hp.ne_zero, Complex.norm_natCast_cpow_of_pos hp.pos]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by simpa using hs)

/-- One projection: if `B` bounds `|∑_{n ∈ A} a_n χ(n)|` for every `χ` with `|χ(p)| ≤ 1`, it also
bounds the part of the sum with `g(n) = c`, by averaging over roots of unity. -/
private lemma norm_sum_filter_le_of_forall (a : ℕ → ℂ) {A : Finset ℕ} {B : ℝ}
    (hB : ∀ χ : ℕ →*₀ ℂ, (∀ p, p.Prime → ‖χ p‖ ≤ 1) → ‖∑ n ∈ A, a n * χ n‖ ≤ B)
    (g : ℕ → ℕ) (hg : ∀ m n, m ≠ 0 → n ≠ 0 → g (m * n) = g m + g n) (c : ℕ) (χ : ℕ →*₀ ℂ)
    (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ A with g n = c, a n * χ n‖ ≤ B := by
  set M := A.sup g + c + 1
  set ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have g1 : g 1 = 0 := by have := hg 1 1 one_ne_zero one_ne_zero; simpa using this
  have hex : ∀ t, ∃ χ' : ℕ →*₀ ℂ, ∀ n : ℕ, n ≠ 0 → χ' n = χ n * ζ ^ (t * g n) := fun t ↦
    exists_hom_of_forall_ne_zero _ (by simp [g1]) fun m n hm hn ↦ by
      rw [map_mul, hg m n hm hn, mul_add, pow_add]; ring
  choose χt hχt0 using hex
  have hχt : ∀ t n, χt t n = χ n * ζ ^ (t * g n) := fun t n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    exact hχt0 t n hn
  have hbt : ∀ t, ‖(ζ ^ (t * c))⁻¹ * ∑ n ∈ A, a n * χt t n‖ ≤ B := fun t ↦ by
    rw [norm_mul, norm_inv, norm_pow, hζ1, one_pow, inv_one, one_mul]
    exact hB _ fun p hp ↦ by rw [hχt, norm_mul, norm_pow, hζ1, one_pow, mul_one]; exact hχ p hp
  have hsum : ∑ t ∈ range M, (ζ ^ (t * c))⁻¹ * ∑ n ∈ A, a n * χt t n =
      M * ∑ n ∈ A with g n = c, a n * χ n := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have e : ∀ t, (ζ ^ (t * c))⁻¹ * (a n * χt t n) = a n * χ n * (ζ ^ g n / ζ ^ c) ^ t := by
      intro t; rw [hχt, div_pow, ← pow_mul, ← pow_mul, mul_comm (g n), mul_comm c]; ring
    simp_rw [e]
    rw [← mul_sum]
    have hgM : g n < M := by have := le_sup (f := g) hn; omega
    split_ifs with h
    · rw [h, div_self (pow_ne_zero _ hζ0)]
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      ring
    · have hne : ζ ^ g n / ζ ^ c ≠ 1 := fun h' ↦ h
        (hζ.pow_inj hgM (by omega) ((div_eq_one_iff_eq (pow_ne_zero _ hζ0)).1 h'))
      rw [geom_sum_eq hne, div_pow, ← pow_mul, ← pow_mul, mul_comm (g n), mul_comm c, pow_mul,
        pow_mul, hζ.pow_eq_one]
      simp
  have h2 : ‖(M : ℂ) * ∑ n ∈ A with g n = c, a n * χ n‖ ≤ M * B := by
    rw [← hsum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ ↦ hbt t).trans ?_)
    simp
  rw [norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 (by exact_mod_cast (by omega : 0 < M))

/-- **Projections.** If `g` is completely additive with values in `ℕ`, the part of the Dirichlet
polynomial with `g(n) = c` satisfies the same bound. -/
theorem norm_sum_filter_mul_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (g : ℕ → ℕ)
    (hg : ∀ m n, m ≠ 0 → n ≠ 0 → g (m * n) = g m + g n) (c : ℕ) (χ : ℕ →*₀ ℂ)
    (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N with g n = c, a n * χ n‖ ≤ dirichletSup a N :=
  norm_sum_filter_le_of_forall a (norm_sum_mul_le_dirichletSup a N) g hg c χ hχ

/-- The same for finitely many completely additive functions. -/
theorem norm_sum_filter_forall_mul_le_dirichletSup {ι : Type*} (S : Finset ι) (a : ℕ → ℂ)
    (N : ℕ) (g : ι → ℕ → ℕ) (hg : ∀ i ∈ S, ∀ m n, m ≠ 0 → n ≠ 0 → g i (m * n) = g i m + g i n)
    (c : ι → ℕ) (χ : ℕ →*₀ ℂ) (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N with ∀ i ∈ S, g i n = c i, a n * χ n‖ ≤ dirichletSup a N := by
  classical
  induction S using Finset.induction_on generalizing χ with
  | empty => simpa using norm_sum_mul_le_dirichletSup a N χ hχ
  | insert i S _ ih =>
    have := norm_sum_filter_le_of_forall a (A := (Icc 1 N).filter fun n ↦ ∀ i ∈ S, g i n = c i)
      (fun χ hχ ↦ ih (fun j hj ↦ hg j (mem_insert_of_mem hj)) χ hχ) (g i)
      (hg i (mem_insert_self i S)) (c i) χ hχ
    rw [filter_filter] at this
    convert this using 4 with n
    simp [and_comm]

/-- `|a_n| ≤ ‖∑_{n ≤ N} a_n n^{-s}‖_∞`. -/
theorem norm_coeff_le_dirichletSup (a : ℕ → ℂ) {n N : ℕ} (hn : n ∈ Icc 1 N) :
    ‖a n‖ ≤ dirichletSup a N := by
  obtain ⟨χ, h1, h2⟩ := exists_monoidWithZeroHom_apply_prime fun _ ↦ 1
  have h := norm_sum_filter_forall_mul_le_dirichletSup (Nat.primesLE N) a N
    (fun p m ↦ m.factorization p)
    (fun p _ m k hm hk ↦ by rw [Nat.factorization_mul hm hk]; rfl) (fun p ↦ n.factorization p) χ
    fun p hp ↦ by rw [h1 p hp]; simp
  have e : {m ∈ Icc 1 N | ∀ p ∈ Nat.primesLE N, m.factorization p = n.factorization p} = {n} := by
    ext m
    rw [mem_filter, mem_singleton]
    refine ⟨fun ⟨hm, h⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hn, fun _ _ ↦ rfl⟩⟩
    rw [mem_Icc] at hm hn
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p ↦ ?_
    by_cases hp : p ∈ Nat.primesLE N
    · exact h p hp
    · have hz : ∀ k ≤ N, k.factorization p = 0 := fun k hkN ↦ by
        rcases le_or_gt p N with h | h
        · exact Nat.factorization_eq_zero_of_not_prime _ fun hp' ↦
            hp (Nat.mem_primesLE.2 ⟨h, hp'⟩)
        · exact Nat.factorization_eq_zero_of_lt (hkN.trans_lt h)
      rw [hz m hm.2, hz n hn.2]
  rw [e, sum_singleton, h2 n (by rw [mem_Icc] at hn; omega)] at h
  simpa [Finsupp.prod] using h

/-- The infimum in the definition of `S(N)` is attained: `∑ |a_n| ≤ S(N) ‖Q‖_∞`. -/
theorem isLeast_dirichletSidon (N : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ a : ℕ → ℂ, ∑ n ∈ Icc 1 N, ‖a n‖ ≤ C * dirichletSup a N}
      (dirichletSidon N) := by
  refine IsClosed.isLeast_csInf ?_ ⟨N, Nat.cast_nonneg N, fun a ↦ ?_⟩ ⟨0, fun C hC ↦ hC.1⟩
  · refine IsClosed.and isClosed_Ici ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_id.mul continuous_const)
  · refine (sum_le_card_nsmul _ _ _ fun n hn ↦ norm_coeff_le_dirichletSup a hn).trans_eq ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- `∑_{n ≤ N} |a_n| ≤ S(N) ‖∑_{n ≤ N} a_n n^{-s}‖_∞`. -/
theorem sum_norm_le_dirichletSidon_mul (a : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖a n‖ ≤ dirichletSidon N * dirichletSup a N :=
  (isLeast_dirichletSidon N).1.2 a

end BohnenblustHille
