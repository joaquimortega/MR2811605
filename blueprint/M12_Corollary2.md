# M12. Corollary 2 (`Corollary2.lean`), Section 5
`L = logScale`; n_k = 2^k.
**summable_exp_neg_mul_logScale**: for k ≥ 4, `log log 4^k ≥ 1`, so `L(4^k) ≥ √(k log 4) ≥ √k`; `exp(-ε√k)` is summable (`≤ C/k²`).
**First half**, c < 1/√2 (we may suppose c ≥ 0: the exponential is monotone in c). Take c < c' < 1/√2. The display of the paper is right (NOTEBOOK 1.4), but here the comparison is block by block: for n ∈ (n_k, n_{k+1}], `n^{-1/2} ≤ n_k^{-1/2}` and `L(n) ≤ L(n_{k+1})`; so the block sum is ≤ `2^{-k/2}exp(cL(2^{k+1}))Σ_{n≤2^{k+1}}|a_n| ≤ 2^{-k/2}exp(cL(2^{k+1})) S(2^{k+1}) C log(2^{k+1}) ‖f‖` (Theorem 3 upper, Lemma 4) `≤ C'√2 (k+1) exp((c-c')L(2^{k+1}))`, summable by the lemma `Summable fun k ↦ k^j * exp(-ε L(b^k))` (b > 1, ε > 0; scratch rv3_logScale, which contains `summable_exp_neg_mul_logScale`). No monotonicity of the weight is needed. L is monotone for t ≥ e.
 Passing from blocks to the series: nonnegative terms, bounded partial sums (`summable_of_sum_range_le`), each partial sum is below finitely many blocks.
 n = 0, 1, 2: `log log n` is not positive; in Lean the root is 0 (NOTEBOOK: in the paper the sum has to start at n = 3, or these terms ignored).
**Second half**, c > 1/√2. Put `4ε = c - 1/√2`. For k ≥ k_0 let `Q_k = Σa_n^{(k)}n^{-s}` be the polynomial of `eventually_exists_dirichletSup_le_one` with N = 4^k = n_{2k}: coefficients in (4^{k-1}, 4^k], `‖Q_k‖ ≤ 1`, `Σ|a_n^{(k)}| ≥ 2^k exp(-(1/√2+ε)L(4^k))`: this is (16). As in the paper `f(s) = Σ_{k≥k_0} exp(-εL(4^k)) Q_k(s)`.
 - *f ∈ ℋ^∞*: `|Q_k(s)| ≤ 1` for Re s ≥ 0 (`norm_dirichletPoly_le_of_re_nonneg`), the constants are summable: uniform convergence, f is holomorphic and bounded (`differentiableOn_tsum_of_summable_norm`).
 - *Coefficients*: the supports are disjoint, `a_n = exp(-εL(4^k))a_n^{(k)}` for n ∈ (4^{k-1}, 4^k]. NOTEBOOK 1.5: the paper takes polynomials with coefficients in [1, n_{2k}) and needs the interference of the other Q_j to be small ("for some constant C"); with n_{2(j+1)} = 4n_{2j} the coefficients decrease only by a factor of about 1/2 from one j to the next, and this step is not clear.
   With coefficients in the window it is an identity with C = 1. `|a_n| ≤ 1` (`norm_coeff_le_dirichletSup`), so the series converges absolutely for Re s > 1, and its partial sums converge to f(s) (sum over the blocks: `HasSum.sigma`, or: the partial sum up to N differs from the sum over whole blocks by the tail of an absolutely convergent series).
 - *Divergence*: on the block k, `n^{-1/2} ≥ 2^{-k}`, `L(n) ≥ L(4^{k-1})` and `L(4^k) - L(4^{k-1})` is small: `L(4^{k+1}) ≤ (1+1/k)L(4^k)` for k ≥ 2 (`logScale_pow_succ_le`, scratch rv3_logScale), so L(4^{k-1}) ≥ (1-1/k)L(4^k). Block sum ≥ `2^{-k}exp(cL(4^{k-1}))exp(-εL(4^k))2^k exp(-(1/√2+ε)L(4^k)) = exp((c-1/√2-2ε)L(4^k) - c(L(4^k)-L(4^{k-1}))) → ∞`. The sums over disjoint blocks of a summable series tend to 0: contradiction.
**Corollary 2**: IsLUB: 1/√2 is an upper bound by the second half; if B is an upper bound then every c < 1/√2 is ≤ B, so 1/√2 ≤ B. Last statement: c = 0.
**Shorter steps (rv3).** n = 0 and n = 1 are in no block (n_k, n_{k+1}]: two separate terms.
 - *f(s) is the limit of the partial sums*: the whole sequence converges, because `|a_n| ≤ 1` and Re s > 1; the subsequence N = 4^K is `Σ_{k≤K} e^{-εL(4^k)}Q_k(s) → f(s)`; the limits agree. No `HasSum.sigma`.
 - *Definition of a*: `a n = exp(-εL(4^k)) a_n^{(k)}` with `k = Nat.clog 4 n`, and 0 if k < k_0; take k_0 ≥ 1.
 - *Contradiction*: each block sum is ≤ the `tsum` (`Summable.sum_le_tsum`), and the block sums are not bounded.
 - Exponents checked: with 4ε = c - 1/√2, `c - 1/√2 - 2ε = 2ε > 0`.

## Implementation notes
- The first half is proved for `c ≥ 0` (`summable_of_nonneg_of_lt`) with a general criterion for dyadic blocks (`summable_of_summable_dyadic`), and `summable_of_lt` follows by monotonicity in `c`.
- The function of the second half is constructed for general blocks of coefficients with disjoint supports (`exists_isHardyDirichlet_of_blocks`), and then applied to the polynomials of M10.
- The increments of `L(4^k)` are controlled with `L(4^{k+1}) ≤ (1 + 1/k) L(4^k)` (`logScale_pow_succ_le`).

Quality pass:
- The lemmas on `L(b^k)` are in `LogScale.lean`.
- Convergence of the partial sums for `Re s > 1` uses Mathlib's `LSeriesSummable_of_bounded_of_one_lt_re` (`exists_tendsto_dirichletPoly_of_norm_le`); the coefficients are bounded by `Σ_k e_k`.
- The steps are `sum_dyadic_block_le` (first half); `clog_four_eq`, `dirichletPoly_four_pow_eq_sum_blocks`, `exists_blocks`, `le_sum_block` and `mul_logScale_four_pow_sub_le` (second half).
