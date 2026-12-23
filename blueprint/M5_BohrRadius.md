# M5. Bohr radius, lower estimates (`BohrRadius.lean`, `BohrRadiusLower.lean`), Section 4
**Lemma 3 (Wiener).** Let z be a point of the closed polydisc and `q(λ) = P(λz) = Σ_m P_m(z) λ^m`, `|q| ≤ 1` on the closed disc. Let ω be a primitive m-th root of 1; `(1/m)Σ_{t<m} q(ω^t λ) = Σ_{m | j} P_j(z)λ^j = G(λ^m)`, with `G(u) = Σ_i P_{im}(z)u^i`, a polynomial, `|G| ≤ 1` in the closed disc (every u is some λ^m), `G(0) = P_0`, `G'(0) = P_m(z)`.
Schwarz–Pick at 0: `|G'(0)| ≤ 1 - |G(0)|²`. Tau Ceti `SchwarzPick/Derivative.lean`, `norm_deriv_div_one_sub_norm_sq_le`, needs a map into the *open* disc: apply it to `sG`, 0 < s < 1, and let s → 1. (Or: by the maximum principle either G is constant of modulus 1, or it maps into the open disc.) Alternative without polynomials in u: `supNorm_weightedHomogeneousComponent_le`-type averages.
**The definition.** For r > 0 the property "`Σ‖a_α z^α‖ ≤ ‖P‖` for all `‖z_i‖ < r`" is equivalent to `Σ|a_α| r^{|α|} ≤ ‖P‖` (z = (s,…,s), s → r; conversely monotonicity). The set S of these r is: an interval starting at 0 (monotone), closed on the right (if `‖z_i‖ < sSup S` for all i, take the largest `‖z_i‖` and r ∈ S above it; no continuity), bounded by 1 (P = z_1 needs n ≥ 1), nonempty (Proposition below with r = 1/(3n), or `one_third_mul_sqrt_le_bohrRadius`). So `sSup S ∈ S`. Order of the file: the criterion in the form `r ∈ S`, (9) left, `isGreatest_bohrRadius`, the rest.
**Criterion** (`le_bohrRadius_of_tsum_le`). By homogeneity suppose `‖P‖ = 1` (P = 0 trivial). For |z_i| < r: `Σ|a_αz^α| ≤ |a_0| + Σ_{m≥1} r^m Σ_{|α|=m}|a_α| ≤ |a_0| + Σ_{m≥1} r^m S(m,n)‖P_m‖ ≤ |a_0| + (1-|a_0|²)Σ_{m≥1} r^m S(m,n) ≤ |a_0| + (1-|a_0|²)/2 ≤ 1` (`|a_0| ≤ 1`; the last step is `(1-|a_0|)² ≥ 0`). The sum over m is finite (up to the degree of P).
 NOTEBOOK: the paper writes `Σ_{m>1}` in this proof (three times); it must be `m ≥ 1`. The term m = 1 has `S(1,n) = 1`.
**(9), left.** `S(m,n) ≤ √D ≤ n^{m/2}` (D ≤ n^m), r = 1/(3√n): `r^mS(m,n) ≤ 3^{-m}`, sum 1/2. For n = 1 this gives K_1 ≥ 1/3.
**K_n ≤ 1/3.** For 0 < a < 1 the function `(a - z_1)/(1 - a z_1)` has modulus ≤ 1; take polynomials: `f_a = a - (1-a²)Σ_{k≥1}a^{k-1}z^k`. With r ∈ S and the truncation of f_a(sz), 0 < s < 1, or directly: the partial sums T_M of f_a satisfy `‖T_M‖ ≤ 1 + (1-a²)a^M/(1-a)`, so `a + (1-a²)Σ_{k=1}^{M} a^{k-1}r^k ≤ 1 + (1+a)a^M`; M → ∞: `a + (1-a²) r/(1-ar) ≤ 1`, i.e. `(1+a) r ≤ 1 - ar`,
 `r ≤ 1/(1+2a)`; a → 1. The polynomial in one variable is put in `MvPolynomial (Fin n)` through `X 0` (n ≥ 1).
**Theorem 2** and **b(n) ≥ 1/√2 + o(1)**, `D = binom(n+m-1, m)`. The argument of the paper (Corollary 1, Lemma 3, estimates of D and m!), arranged so that both follow from one estimate (SIMPLIFICATION, proposed by the referee rv2; Lean proof in scratch).
**Step 1.** For `m, n ≥ 1`: `S(m,n) ≤ e m (√2)^m √(D/n)`. For `m, n ≥ 2`: `(n/m)^m ≤ n^m/m! ≤ D` (`Nat.pow_le_choose`, `Nat.factorial_le_pow`), so `√(n/m) ≤ D^{1/(2m)}` and `D^{(m-1)/(2m)} = √D/D^{1/(2m)} ≤ √m √(D/n)`; insert this in Corollary 1, with `(1+1/(m-1))^{m-1} ≤ e`. For `m = 1`, `D = n` and `S(1,n) = 1`. For `n = 1`, `D = 1` and (8) gives `S ≤ 1`.
So with `r = c√(log n/n)`: `r^m S(m,n) ≤ e m (√2)^m (r^{2m} D/n)^{1/2}`, and only `r^{2m} D/n` has to be estimated. Always `D ≤ (n+m)^m/m!` (`Nat.choose_le_pow_div`).
**Step 2, uniform bound.** Let `n ≥ 2` and `2e log n ≤ √n`. Then `(log n/n)^m D/n ≤ 4`, so `r^m S(m,n) ≤ 2e m (√2c)^m` for all `m ≥ 1`.
*`m² ≤ n`*: `(n+m)^m ≤ n^m e^{m²/n} ≤ e n^m` and `(log n)^m/m! ≤ n` (`Real.pow_div_factorial_le_exp`): the quantity is `≤ e`.
*`m² > n`*: `n + m ≤ 2√n·m` and `m^m/m! ≤ e^m`, so `D ≤ (2e√n)^m` and the quantity is `≤ (2e log n·√n/n)^m ≤ 1`.
**Step 3.** For fixed `m`, `D ≤ n^m` (`Nat.multichoose_eq`, Tau Ceti `Nat.multichoose_le_pow`), so `r^{2m}D/n ≤ c^{2m}(log n)^m/n → 0` (`Real.isLittleO_pow_log_id_atTop`).
**Step 4.** If `c ≤ 0`, the left side is `≤ 0 < K_n` for `n ≥ 1`. If `0 < c < 1/√2`, then `√2c < 1`, `Σ 2e m(√2c)^m < ∞` (`summable_pow_mul_geometric_of_norm_lt_one`), and by `tendsto_tsum_of_dominated_convergence` `Σ_{m≥1} r^m S(m,n) → 0`; so it is `≤ 1/2` for `n` large, and the criterion applies.
*Theorem 2.* `(log n/n)^m D/n ≤ (2e)^m` for all `m ≥ 1`, `n ≥ 2` (`m ≤ n`: `D ≤ (2n)^m/m!`; `m > n`: `D ≤ (2e)^m`), so with `r = ε√(log n/n)` Step 1 gives `r^m S(m,n) ≤ e m (2√e ε)^m`; `ε = 1/(32√e)` makes the sum `≤ 1/2`. n = 1: `log 1 = 0` and K_1 > 0.
`exists_tendsto_zero_le_bohrRadius_div`: take `ε n = min 0 (b(n) - 1/√2)`.
The remark of the paper about (8): NOTEBOOK 1.2.
**[16, Th. 2.2].** `s = sup_m C_m^{1/m}` is finite (`C_m = S(m,n) ≤ n^{m/2}`) and ≥ 1. Lower: r = 1/(3s): `r^mS(m,n) ≤ 3^{-m}`. Upper: for P m-homogeneous `K_n^m Σ|a_α| ≤ ‖P‖`, so `S(m,n) ≤ K_n^{-m}`, `C_m^{1/m} ≤ 1/K_n`.

## Implementation notes
The Lean proofs follow this document. Differences and details:
* The radii of the definition form the private set `bohrSet n`; `r ∈ bohrSet n` is equivalent to `Σ|a_α| r^{|α|} ≤ ‖P‖` for all `P`. The criterion, (9) left and the lower bound of [16, Th. 2.2] are first proved as memberships (the last two through `mem_bohrSet_of_le_pow`: `r^m S(m,n) ≤ 3^{-m}`).
* Lemma 3: z is taken on the torus (`supNorm_le_of_forall_torus`), `G` is the `Polynomial ℂ` with `G.coeff k = P_{km}(z)`, and Schwarz–Pick is applied to `tG`, `t → 1`.
* `K_n ≤ 1/3`: on the circle the partial sum is exactly `(a-w)/(1-aw) + (1-a²) w (aw)^M/(1-aw)`.
* Theorem 2 has `γ = 1/(32√e)`.
* `(n/m)^m ≤ D` is the public lemma `div_pow_le_choose`; its consequence `D^{(m-1)/(2m)} √(n/m) ≤ √D` is `rpow_choose_mul_sqrt_div_le`, also used in M6. Both are in `BohrRadiusLower.lean`.
* Two files: `BohrRadiusLower.lean` has Theorem 2 and `b(n) ≥ 1/√2 + o(1)`; `BohrRadius.lean` has the rest.
* Lemma 3: the average over the roots of unity is Tau Ceti's `IsPrimitiveRoot.sum_range_pow_pow_eq`.
* SIMPLIFICATION (not formalized): Lemma 3 also follows from Parseval applied to `f(λ)(1+βλ^m)`, `f(λ) = P(λz)`, with `|β| = |c_0|` and `βc_0` in the phase of `c_m`.
