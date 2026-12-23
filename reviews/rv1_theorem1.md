# Review rv1: modules M0–M4 (norms on the polydisc, (13), Lemmas 1 and 2, Theorem 1, Corollary 1, (1), (2), (6)–(8))

Reviewed: `BohnenblustHille/{Defs,Polydisc,Polar,Blei,Bayart,MainTheorem,Multilinear}.lean`, `blueprint/M0…M4`, NOTEBOOK items of this range, against the PDF.

## Main result
**All 41 statements of these six files are true as written.** I proved each of them in Lean, starting from `Defs.lean` only. `scratch/Integrated.lean` contains the proofs, then the 41
statements copied from the files, each closed by the corresponding proof, then `#print axioms` for each: only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. So there is no junk-value problem left for
empty σ, n = 0, m = 0, m = 1 or casts. What remains are superfluous hypotheses (two of them block an implementer), docstrings, and gaps or wrong names in the blueprint.

| Module | Statements | Blueprint proof |
|---|---|---|
| M0 `Defs`, `Polydisc` | true, faithful; findings 2, 4, 5, 6 | right; small gaps (9) |
| M1 `Polar` | true, faithful; findings 3, 4 | right, coefficient argument included; library lemmas in (10) make it short |
| M2 `Blei` | true, faithful; finding 3 | right, all exponents checked; wrong library names (11) |
| M3 `Bayart` | true, faithful | right in outline, step A too incomplete for a cheap implementer: replacement in (8) |
| M4 `MainTheorem`, `Multilinear` | true, faithful; findings 1, 3 | right; case n = 1 of (7) missing (7) |

No blocker. Majors: 1, 2, 7, 8.

## Findings on the statements
1. **`theorem1`, `corollary1`: `hn : 1 < n` is unused. MAJOR (process).** `theorem1` is `bohnenblustHille` for σ = `Fin n`, which does not need n > 1; the linter then reports "Variable name `hn` is not explicitly referenced" (tested), and
   GUIDE_impl forbids `_hn`, `have _ := hn` and suppression. `corollary1` uses `hn` only to pass it to `theorem1`. Both are true for every n (n = 0: `sidonConst m 0 = 0`; n = 1: binom = 1).
   *Fix*: delete `(hn : 1 < n)` in both, and add to the docstrings "The paper assumes also `n > 1`, which is not needed." `corollary1` becomes `theorem corollary1 {m : ℕ} (hm : 1 < m) (n : ℕ) : …` (or keep `{m n : ℕ}`).
   Then regenerate `BohnenblustHilleChallenge.lean`, which contains both. These are stronger statements than the printed ones, so nothing is lost.
2. **`supNorm_nonneg`: `[Finite σ]` is unused. MAJOR (process).** The proof is `Real.iSup_nonneg fun _ ↦ norm_nonneg _`; `linter.unusedSectionVars` fires (tested), and the implementer may not change the statement.
   The same instance is not needed in `bddAbove_range_norm_eval`, `norm_eval_le_supNorm`, `supNorm_le_of_forall_torus`, `exists_torus_norm_eval_eq_supNorm`, `exists_torus_eval_eq_supNorm`, `supNorm_le_coeffSum`,
   `supNorm_weightedHomogeneousComponent_le`, `supNorm_homogeneousComponent_le`, `norm_eval_le_pow_mul_supNorm`: with `eval_eq` (sum over `α.support`) in place of `eval_eq'` the proofs work for any σ, and the linter fires on them too.
   *Fix*: delete `variable [Finite σ]`, and write `[Finite σ]` explicitly in the two theorems whose proof uses it (through Parseval): `supNorm_eq_zero_iff`, `norm_coeff_le_supNorm`. Proofs: `scratch/PolydiscProofs.lean`.
   Minimal alternative: move only `supNorm_nonneg` before `variable [Finite σ]`; then the other proofs must be written so that they use the instance.
3. **Hypotheses on m that are not needed. minor, but recommended before the freeze.**
   - `bohnenblustHille`: true for `1 ≤ m` (for m = 1 the constant is `(1 + 1/0)^0 √1 (√2)^0 = 1`). *Fix*: `(hm : 1 ≤ m)`. This is useful: for m = 1 it is `∑ |a_α| ≤ ‖P‖` for a general finite σ, the "general form of S(1) = 1" that M4 announces "if convenient" and
     M9 needs, and that is at present stated nowhere. It also gives `corollary1` for `1 ≤ m`, `sidonConst_one` in one line, and no case distinction in (7). It is false for m = 0 (left side 1, right side 0 for P = 1; `scratch/Edge.lean`), so `1 ≤ m` is optimal.
     If you prefer to keep `2 ≤ m`, add to `MainTheorem.lean`: `theorem coeffSum_le_supNorm_of_isHomogeneous_one {σ : Type*} [Finite σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous 1) : coeffSum P ≤ supNorm P`.
   - `sum_sqrt_sum_classCard_mul_le` (14): `hm : 1 ≤ m` is not needed. *Fix*: delete it (needed for the previous item).
   - `norm_polarForm_update_le`: `hm : 2 ≤ m` is not needed (`k : Fin m` gives m ≥ 1, and m = 1 is `|P(w)| ≤ ‖P‖`). *Fix*: delete it (needed for the previous item).
   - `blei`: `hm : 1 ≤ m` is not needed (m = 0 is `1 ≤ 1`, closed by `simp`). Delete it, or keep it (an induction from 1 uses it).
   - `exists_sidonConst_le_pow_mul` (7): `1 ≤ n` is not needed (n = 0, m ≥ 1: the left side is 0). *Fix*: `∀ m n : ℕ, 1 ≤ m → …`. `1 ≤ m` is needed (m = 0, n ≥ 2: `1 ≤ n^{-1/2}` fails).
   - `norm_eval_le_pow_mul_supNorm`: `hr : 0 < r` is not needed either (`scratch/R0.lean`), but the natural proof uses it: keep it.
4. **`classCard_pos`, `classCard_le_mul_classCard_removeNth`: `[Finite σ]` is not needed. minor.** The class is the range of `τ ↦ i ∘ τ` on a finite group, so it is finite for every σ. *Fix*: delete `[Finite σ]` in both.
5. **`logScale`, docstring. minor.** "For `x < e` the root is taken of a negative number and the value is `0`" is false for `1/e < x < 1`: there `log x < 0`, `Real.log (Real.log x) = log |log x| < 0`, and `logScale x > 0` (proved in `scratch/T1.lean`).
   *Fix*: "For `1 ≤ x ≤ e` the product is `≤ 0` and the value is `0`; in particular `logScale 1 = logScale 2 = 0`." The definition is used only at integers and is right.
6. **`norm_eval_le_pow_mul_supNorm`, docstring. minor.** It says "A polynomial of degree at most `m`", the hypothesis is that `P` is `m`-homogeneous. *Fix*: "An `m`-homogeneous polynomial is at most `r ^ m ‖P‖_∞` on the polydisc of radius `r`."

Checked and right, no change:
 - Exponents and casts, with `pp.coercions.types`: `2 * m / (m + 1)`, `(m + 1) / (2 * m)`, `((m : ℝ) - 1) / (2 * m)` are computed in ℝ; `m - 1` in the powers and `n + m - 1` in the binomial coefficient in ℕ, which is harmless (n = 0, m ≥ 1: `binom(m-1, m) = 0` and P = 0; n = m = 0: 1). `√2 ^ m` is `(√2)^m`.
 - Edge values. `sidonConst m 0 = 0` for m ≥ 1 (the only polynomial is 0), `= 1` for m = 0; `sidonConst 0 n = 1`. `unconditionalConst m 0 = 1` by the condition `1 ≤ C`; so `1 ≤ n` in `sidonConst_eq_unconditionalConst`, `one_le_sidonConst`, `sidonConst_one` is needed. `bohrRadius 0 = 0` (sSup of an unbounded set); all statements on it in `BohrRadius.lean` and `RandomPolynomials.lean` assume `1 ≤ n`, are for n = 1, or for n large (I read only their hypotheses).
 - `harris`: `(μ j) ^ (μ j) = 0 ^ 0 = 1` for μ_j = 0, m = 0 and k = 0 are right. It is (13), with "m_j entries equal to z⁽ʲ⁾" coded by `g`, on the closed polydisc.
 - The `insertNth` form of (14): `k.insertNth a i` runs exactly once over the indices with `i_k = a`, `i^k = i`; the weight is `|i^k|` and `polarCoeff` is `b_i`. With degree m + 1 the constant `(1 + 1/m)^m (√2)^m` is the one of the paper.
 - `bohnenblustHille_multilinear`: `hm : 1 ≤ m` is needed (m = 0: 1 ≤ M fails). M ≥ 0 follows from `hM` at z = 0. `littlewood_four_thirds` is the display on p. 485.
 - `Defs`: `supNorm`, `coeffSum`, `sidonConst`, `unconditionalConst`, `polarCoeff`, `polarForm` agree with pp. 487 and 490–491. `volume` on `UnitAddTorus σ` is the product of the volumes of ℝ/ℤ, of total mass 1.

## Findings on the blueprint
7. **M4, inequality (7), n = 1 and m ≥ 2. MAJOR (gap).** "D ≤ n^m … Corollary 1; m = 1 by S(1,n) = 1" leaves n = 1, m ≥ 2 uncovered, because `corollary1` assumes n > 1. *Fix*: with findings 1 and 3 there is nothing to do. Otherwise: for n = 1, `sidonConst_le_sqrt_choose` gives `S(m,1) ≤ √(binom(m,m)) = 1 ≤ C^m · 1`.
   Explicit constant: with m = k + 1, `(1+1/k)^k ≤ 3`, `√(k+1) ≤ 2^k`, `√2 ≤ 3/2`, so the product is `≤ 3·3^k ≤ 6^{k+1}`: C = 6. For `D ≤ n^m` use directly `MvPolynomial.card_support_le_pow_of_isHomogeneous` (Tau Ceti `RingTheory/MvPolynomial/Homogeneous/Basic`), so that the binomial coefficient does not appear.
   Order: the set in `isLeast_sidonConst` is nonempty by (8), which comes later in the file. Prove first, as a helper, `coeffSum P ≤ √(binom(n+m-1,m)) * supNorm P` for one polynomial. `IsClosed.csInf_mem` is not needed: if `supNorm P > 0`, `coeffSum P / supNorm P ≤ C` for all C of the set, so it is `≤ sInf` (`le_csInf`); if it is 0, P = 0.
8. **M3, step A. MAJOR (incomplete).** The argument is right, but these steps are not explained and each is work for an implementer: that a disc is `IsSimplyConnected`; `a_k = Σ g_i h_j` for Taylor coefficients of non-polynomial functions; Bessel's inequality on the circle of radius r. A complete proof without any of them, formalized in `scratch/HardyLittlewood.lean`:
   - *Factorization, one root at a time.* Say that p *has a factorization* if there are a polynomial F and functions g, h holomorphic in 𝔻 with `p = g h`, `|g|² ≤ |F|`, `|h|² ≤ |F|` in 𝔻 and `|F| = |p|` on the circle. If p and q have one, so has pq (multiply everything). A constant c has one: `F = c`, `g = h = c^{1/2}`.
     `z - a` with |a| < 1: `F = 1 - āz`, `h = (1 - āz)^{1/2}`, `g = (z-a)/(1-āz) · h`; from `|1-āz|² - |z-a|² = (1-|a|²)(1-|z|²)` one gets `|g| ≤ |h|` in 𝔻 and `|F| = |z-a|` on the circle.
     `z - a` with |a| ≥ 1: `F = z - a`, `g = h = (-a)^{1/2}(1 - z/a)^{1/2}`. The roots are principal branches (`Complex.cpow`, exponent 1/2), holomorphic because `Re(1 - dz) > 0` for |d| ≤ 1, |z| < 1 (`DifferentiableAt.cpow_const`).
     Now `p = c ∏(z - a_i)` (`(IsAlgClosed.splits p).eq_prod_roots`) and induction on the multiset of roots.
   - *Polynomials G, H.* `|(GH)_k|² ≤ (k+1) Σ_{i+j=k}|G_i|²|H_j|²`, hence `Σ_{k<N}|(GH)_k|²/(k+1) ≤ (avg|G|²)(avg|H|²)` on the unit circle, by `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
   - *Fixed r < 1.* The functions `g(rz)`, `h(rz)` are uniform limits on the closed unit disc of polynomials `G_n`, `H_n` (`DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesOnBall.tendstoUniformlyOn`), with error δ_n = 1/(n+1). If `|g|, |h| ≤ K` on 𝔻 (F is bounded), then
     `avg|G_n|² ≤ avg|F(r·)| + δ_n(2K+1)`, the same for H_n, and `|p(rz) - G_nH_n(z)| ≤ δ_n(2K+1)`, so the coefficients of `G_nH_n` tend to `p_k r^k` (a coefficient is at most the maximum on the circle). The limit n → ∞ gives `Σ_k |p_k r^k|²/(k+1) ≤ (avg_{|z|=r}|F|)²`.
   - *r → 1*: the left side is a polynomial in r, and `r ↦ circleAverage |F| 0 r` is continuous (`Real.Continuous.circleAverage`). Finally `avg_{|z|=1}|F| = avg_{|z|=1}|p|` (`Real.circleAverage_congr_sphere`).

   Step B and step C are right. For C the form that works well is for families `c : (Fin n → Fin N) → ℂ` (sums over a finite type, `Fin.consEquiv`), Minkowski as `norm_integral_le_integral_norm` in `EuclideanSpace ℝ (Fin n → Fin N)`, Fubini with `volume_preserving_piFinSuccAbove`, and transport with `volume_measurePreserving_piCongrLeft`: `scratch/BayartProof.lean`.
9. **M0, details. minor.**
   - Item 1: in this Mathlib `Finset.prod_le_one` is the lemma for ordered monoids and has another signature; the needed one is `Finset.prod_le_one₀`.
   - Item 5: `IsPrimitiveRoot.geom_sum_eq_zero` is about ζ itself; here the ratio is `ζ^{wt α - c}`, which need not be primitive. Use: for a, c < M, a ≠ c, `x = (ζ^c)⁻¹ζ^a ≠ 1` by `IsPrimitiveRoot.pow_inj`, and `geom_sum_eq : Σ_{t<M} x^t = (x^M - 1)/(x - 1) = 0`. Take `M = P.support.sup (Finsupp.weight w) + c + 1`.
   - Item 6: use `TauCeti.UnitAddTorus.integral_mFourier` (import `TauCeti.Analysis.Fourier.Kronecker`). Mathlib's own lemmas on `mFourier` are for a file-local measure (`haarAddCircle`), so `orthonormal_mFourier` does not apply directly. There is no global instance that `volume` on `UnitAddCircle` is a probability measure:
     declare `instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩` (then the instance for the torus is found). This is needed also in M3, M4 and M6; put it once, as a public instance, in `Polydisc.lean`.
   - Item 8: `Finset.card_finsuppAntidiag` does not exist; the lemma is `Finset.card_finsuppAntidiag_nat_eq_choose`.
   - `exists_torus_eval_eq_supNorm`: `RCLike.exists_norm_eq_mul_self` gives the phase.
10. **M1, library lemmas. minor.** The coefficient argument in item 5 is right in every detail (including `μ_j = 0`, and `Σ r_j ≤ 1`, which also covers m = 0). The following make M1 short; all are compiled in the store.
   - `exists_perm_comp_eq_iff` is `Sym.ofFn_eq_ofFn_iff.symm.trans Sym.sum_single_eq_sum_single_iff.symm` (`TauCeti.Data.Sym.Basic`). `List.perm_ofFn_iff` does not exist; `Sym.ofFn_surjective` gives an index for every exponent of degree m.
   - `classCard g * ∏ (μ j)! = m!`: `TauCeti.natCard_orbit_mul_natCard_fiberSubgroup`, `TauCeti.natCard_fiberSubgroup` and `TauCeti.mem_orbit_domMulAct_iff` (`TauCeti.GroupTheory.Perm.FiberSubgroup`). The routes through `Multiset.multinomial` or `Finset.sum_pow_eq_sum_piAntidiag` are longer.
11. **M2, names. minor.** I checked the arithmetic in detail: `u p_{m-1} + 2v = p_m` and `u + v = 1` with `u = m/(m+1)`, `v = 1/(m+1)`; `∏ A^{2/m}` to the power u is `∏ A^{2/(m+1)}`; weights in step 3 `(m-1)/(m+1) + 2/(m+1) = 1`; step 5 `2/(m+1) · (m+1)/(2m) = 1/m`. All right, and formalized.
   `Finset.inner_mul_le_norm_mul_norm`, `Finset.inner_le_nnorm_mul_nnorm`, `NNReal.prod_sum_rpow…` do not exist. `ENNReal.lintegral_prod_norm_pow_le` does, but it is quicker to prove
   `∑ j, ∏ i, f i j ^ w i ≤ ∏ i, (∑ j, f i j) ^ w i` (f ≥ 0, w_i > 0, Σ w_i = 1): if some `F_i = Σ_j f_ij = 0` both sides are ≥ 0 and the left one is 0; otherwise `Real.geom_mean_le_arith_mean_weighted` for `f_ij/F_i`, multiplied by `∏ F_i^{w_i}`, and sum over j. The same lemma with two factors gives step 1.
   Prove first the power form `Σ c^{2m/(m+1)} ≤ ∏_k B_k^{2/(m+1)}` by induction, and take the root once at the end. `scratch/BleiProof.lean`.
12. **NOTEBOOK. minor.** Items 1.2 (remark after (8)), 1.8–1.11 agree with the PDF. The crossover of (6) and (8): the largest m for which (6) is better, divided by log n, is 1.18, 1.29, 1.38 for log n = 50, 100, 300, compatible with the limit 1/log 2 = 1.44. One misprint to add to item 11: p. 490, "it adds a level precision" for "a level *of* precision".
    Item 10 can say that Theorem 1 holds for m = 1 also, with constant 1.

## Lean proofs (in `scratch/`, not committed)
`PolydiscProofs.lean` (M0), `PolarProofs.lean` (M1), `BleiProof.lean` (M2), `HardyLittlewood.lean` and `BayartProof.lean` (M3), `MainProof.lean` ((14) and Theorem 1 for m ≥ 1), `SidonProof.lean` (Sidon constants, Corollary 1, (7), (8)), `MultiProof.lean` ((1), (2), Littlewood).
Each compiles alone; `MainProof` and `SidonProof` restate with `sorry` a few lemmas proved in the other files. `Integrated.lean` (generated by `assemble.py`) puts all together without `sorry`. `T1.lean`, `Edge.lean`, `R0.lean`: tests of findings 1, 2, 3, 5.
Before use in the modules: five lines longer than 100 characters, `(…).1`-type linter remarks of the Mathlib set, one deprecated name (`if_neg`).
