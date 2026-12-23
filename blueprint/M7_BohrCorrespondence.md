# M7. Bohr's correspondence (`BohrCorrespondence.lean`)
The paper works with polynomials in `z_j = p_j^{-s}`. A point (z_p) of the polydisc is the same as the completely multiplicative function χ with χ(p) = z_p; `n^{-s}` is χ_s(n) with χ_s(p) = p^{-s}.
**Existence of χ**: `χ n = n.factorization.prod (fun p k ↦ u p ^ k)` for n ≠ 0, χ 0 = 0; multiplicativity from `Nat.factorization_mul`, `Finsupp.prod_add_index'`.
**Main theorem.** Fix N, a; let J = primes ≤ N (a Fintype). For θ ∈ 𝕋^J put `F(θ) = Σ_{n≤N} a_n ∏_{p∈J} θ_p^{v_p(n)}`, continuous.
 1. *Unimodular χ*: by Kronecker's theorem (Tau Ceti `Analysis/Fourier/Kronecker.lean`, `denseRange_coe_add_mul_iff` with θ = 0, ν_p = -log p/(2π), period 1) the points `(p^{-it})_{p∈J}`, t ∈ ℝ, are dense in the torus. Hypothesis: if k ∈ ℤ^J and `Σk_p log p = 0` then k = 0: unique factorization (`∏_{k_p>0}p^{k_p} = ∏_{k_p<0}p^{-k_p}`; `Nat.factorization`,
    neither Mathlib nor Tau Ceti has the independence of the `log p`: `Σ(k_p)⁺log p = Σ(k_p)⁻log p`, so `∏p^{(k_p)⁺} = ∏p^{(k_p)⁻}` in ℕ (`Real.log_prod`, `Real.log_injOn_pos`), and compare `v_q`). `|F(p^{-it})| = |Q(it)| ≤ ‖Q‖_∞`; by density and continuity `|F| ≤ ‖Q‖_∞` on the torus.
 2. *|χ(p)| ≤ 1*: maximum principle in each variable, as in M0.3. It is simplest to use `supNorm_le_of_forall_torus` of `Polydisc.lean` for the polynomial `Σ_{n≤N} a_n ∏ X_p^{v_p(n)}` in `MvPolynomial J ℂ` (import `Polydisc.lean`), and `norm_eval_le_supNorm`.
**Half-plane**: χ_s(n) = n^{-s} for n ≠ 0, χ_s(0) = 0 (needed for s = 0: `0^0 = 1` in Lean), is completely multiplicative and `|p^{-s}| = p^{-Re s} ≤ 1`.
**Projections**: M > g(n) for all n ≤ N, and M > c; ζ a primitive M-th root of 1. `χ_t(n) = χ(n) ζ^{t g(n)}` (n ≠ 0) is completely multiplicative with `|χ_t(p)| ≤ 1`; `(1/M)Σ_{t<M}ζ^{-tc}χ_t(n) = χ(n)1_{g(n)=c}`. Note g(1) = 0. For several g_i: induction on S, applied to the coefficients `a_n 1_{g_i(n)=c_i}`;
 since the statement is about `dirichletSup a N`, do the induction on the statement "for all χ, |Σ_{n: ∀i∈S…} a_nχ(n)| ≤ B": the averaging argument only uses this property for the smaller S (state the step as a private lemma for a general finite set A of indices and a bound B valid for all χ).
**Coefficients**: `|a_n| ≤ ‖Q‖`: projections with g = v_p for all primes p ≤ N (n ≤ N is determined by its exponents), χ = 1 at the primes. Or the mean value of `|Q|²`.
**S(N)**: the set is closed, bounded below, and contains N by the previous estimate (`IsClosed.csInf_mem`).

## Implementation notes
* The proof follows the plan. `BohrCorrespondence.lean` imports `Polydisc.lean` and Tau Ceti's `Analysis/Fourier/Kronecker.lean`.
* Main theorem: the sum is the value at `(χ p)` of a polynomial in `MvPolynomial (Nat.primesLE N) ℂ`; `norm_eval_le_supNorm` and `supNorm_le_of_forall_torus` reduce to the torus, and Kronecker's theorem gives density of the line.
* `χ_s` is built with `χ_s 0 = 0` (private `exists_cpow_hom`).
* Projections: the averaging step is a private lemma for a finite set `A` and a bound valid for all `χ`; the induction on the `g_i` uses it.
* Coefficients: by the projections with `g = v_p`, `p ≤ N`, not by the mean value of `|Q|²`.
* The results from `norm_sum_mul_le_dirichletSup` on depend on the statements of `Polydisc.lean`.
* The polynomial is the private `bohrPoly`; the bound on the torus is `norm_eval_bohrPoly_le`. The three completely multiplicative functions (values at primes, `n^{-s}`, the twists by roots of unity) come from one private lemma, `exists_hom_of_forall_ne_zero`.
