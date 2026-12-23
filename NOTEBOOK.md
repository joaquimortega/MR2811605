# Notebook: The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive (MR2811605)

A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, K. Seip, Ann. of Math. (2) 174 (2011), 485–497. The PDF is authoritative. The numbers of section 1 are used in the list of changes of the corrected version (`fixed/`). `L(x) = √(log x log log x)`; the references [n] are those of the paper.

## 1. Errors, gaps and clarifications
None of them affects a numbered statement: Theorems 1–3, Corollaries 1 and 2 and Lemmas 1–4 are right as stated.
1. **Proof of Theorem 2 (p. 493), the term `m = 1`.** The three sums `Σ_{m>1}` must be `Σ_{m≥1}`. Corollary 1 is for `m ≥ 2`; for `m = 1` one uses `S(1,n) = 1`, and the final estimate holds.
2. **Remark after the proof of Theorem 2 (p. 494): `b(n) ≥ 1/√2 + o(1)`.** The claim is right; what fails is the method as printed, (8) "in the range `m > log n`". With `r = c√(log n/n)`, inequality (8) gives `r^m S(m,n) ≤ (c² e log n/m)^{m/2}`, up to lower order factors; for `m ≈ log n` it is `(c√e)^m`, which is unbounded if `c > 1/√e = 0.606…`, and `1/√2 = 0.707…`. So this choice gives only `1/√e`.
   It is enough to change the threshold: the natural one is `log n/log 2`, where (6) and (8) are asymptotically equal, and any `m > κ log n` with `κ > e/2` works (`2 log n` in `fixed/`); or to use Corollary 1 for all `m`, which is what the formalization does. One also needs that the terms with fixed `m` tend to 0 (dominated convergence), because the bound `m(√2c)^m` alone does not give a sum `≤ 1/2`.
   In the same way the remark after (8) (p. 488), "a nontrivial result only in the range `log n > m`", is not exact: (6) is better than (8) if and only if, asymptotically, `m < log n/log 2`.
3. **Corollary 2, small `n`.** `√(log n log log n)` is not defined for `n = 1, 2` (`log log n` is undefined or negative). The same holds for `n_0 = 1`, `n_1 = 2` in the proof. These terms do not matter; in the formalization the root is 0 there.
4. **Proof of Corollary 2, first display (p. 494).** It is right as printed, but it is not a comparison block by block. The factor `exp(cL(n))` increases, so the term `n` can be larger than the term `k` of its own block (`c = 1/√2`, `n = 4`, `n_k = 2`); but the inner sums start at 1, so `|a_n|` is counted again for all later `k`, and two of them are enough. In the formalization `exp(cL(n_{k+1}))` is used, which gives the same conclusion.
5. **Proof of Corollary 2, second part (pp. 494–495): a gap in the exposition.** The polynomials `Q_k` have coefficients in `[1, n_{2k})`, so they overlap, and the paper says that the interference is controlled because "`a_n^{(j)}` decays sufficiently fast when `j` grows because `n_{2(j+1)} = 4n_{2j}`". In the construction with random signs on smooth numbers (we have not seen [12]) the coefficients decrease only by a factor of about `1/2` from one `j` to the next,
   so the sum of the later ones is comparable with the main term (numerically the quotient is between 0.9 and 1, and seems to tend to 1), and a constant `C` independent of `k` does not follow from this remark; one would have to follow the loss, or use the randomness of the signs. It is simpler to keep in the construction only the integers of `[n_{2(k-1)}, n_{2k})`: the lower bound for the number of smooth integers holds also in this window, the supports are disjoint, (16) is the lower bound itself, and `C = 1`.
   The last step also uses that `L(n_{2k}) - L(n_{2(k-1)})` is bounded, or at least `o(L(n_{2k}))`.
6. **Theorem 3 (p. 489–490).** The paper refers to [12] for the whole proof ("follow the arguments in Section 2.2 of [12] step by step"). A complete proof is in `blueprint/M8`–`M10`.
7. **Bohr radius.** The set in the definition of `K_n` is an interval `(0, K_n]`: that it is nonempty and closed on the right needs an argument (`isGreatest_bohrRadius`). In the relation with the unconditional basis constants (p. 493) the constants `C_m` depend on `n`, and `sup_m` is over `m ≥ 1`.
8. **Formula (13).** `m_j = 0` is allowed, with `0^0 = 1`. The paper does not say where the points `z⁽ʲ⁾` are; it is used on the torus, that is, in the closed polydisc, and it is proved there.
9. **Proof of Theorem 1 (p. 493).** `λ_{i_k}(z)` can be chosen only with `B(…) ≥ 0`, since the value can be 0.
10. **Superfluous hypotheses.** Lemma 1 and Lemma 2 hold also for `m = 1` and `n = 1`; Lemma 3 for polynomials in any set of variables; Theorem 1 for `m = 1` too (with constant 1); Theorem 1 and Corollary 1 for all `n`. (10) and the proof of Theorem 2 are for `n > 1`; Theorem 2 is trivial for `n = 1`.
11. **Misprints.** "such for every" (p. 486), "absolut constant" (p. 488), "is smaller than" for "is not larger than" (p. 491), `dμ` for `dμⁿ` (p. 493), "the right-hand is finite" (p. 494), "Queffeléc" (p. 489), "it adds a level precision" (p. 490).

## 2. Changes with respect to the paper
- **Polynomials** are `MvPolynomial (Fin n) ℂ`, and the intermediate results are for any finite set of variables. `‖P‖_∞` is the supremum on the open polydisc.
- **Dirichlet polynomials.** "Following Bohr, we set `z_j = p_j^{-s}`": a point of the polydisc is given as the completely multiplicative function `χ` with `χ(p_j) = z_j`. The equality of the norms is Kronecker's theorem (in Tau Ceti).
- **`ℋ^∞`**: `f` is holomorphic and bounded in `Re s > 0`, and the partial sums of the series converge to `f(s)` in some half-plane (convergence, not absolute convergence, as in the paper).
- **Lemma 1 (Blei)**, quoted from [3], is proved by induction with Hölder's and Minkowski's inequalities.
- **Lemma 2 (Bayart)** is quoted from [2], where it depends on [10]. The formalized proof is the second one that the paper mentions ([19], [24], [26]): the inequality `(Σ|a_k|²/(k+1))^{1/2} ≤ ‖f‖_1` in one variable, and iteration.
- **(13) (Harris)** is proved with the coefficients of the polynomial `t ↦ P(Σ t_j z⁽ʲ⁾)`.
- **Lemma 3 (Wiener)**: averages over roots of unity and the Schwarz–Pick lemma.
- **Lemma 4** is quoted from [1], where the proof uses Perron's formula. Here it is a convolution on vertical lines with a kernel whose Fourier transform is a trapezoid, and analytic continuation.
- **Theorem 3** is proved with the ideas of Konyagin–Queffélec and de la Bretèche, written again: [12] was not at hand.
- **(9), right inequality** (quoted from [5], where it uses a theorem of Kahane): random signs as an average over a finite set and a net on the torus, with explicit constants, so that the constant 2 holds for all `n > 1`.
- **Optimality of the exponent in (3)**, quoted from [6], follows from the same random polynomials.

## 3. Differences between the TeX file and the PDF
The TeX file (`bohi20.tex`) is an earlier version, compared with the PDF word by word (by a program) and display by display (by eye). The statements and formulas agree with one exception: after (8) the TeX file has "`c^m` with `c < 1`", and the PDF has `c > 1`, which is right. The other differences: "is best possible" / "cannot be improved" (exponent in (3)), the second grant of the third author,
the order of the references [7]/[8] and [14]/[15], abbreviations ("Theorem"/"Th."), the format of the references and addresses. `fixed/base.tex` is the TeX file with these differences removed (except abbreviations and typography).

## 4. Simplifications
- **Theorem 2 and `b(n) ≥ 1/√2 + o(1)`.** Corollary 1 is enough for all `m` (item 1.2). It is convenient to write it as `S(m,n) ≤ e m (√2)^m √(D/n)`, `D = binom(n+m-1, m)`: since `(n/m)^m ≤ D`, `D^{(m-1)/(2m)} = √D/D^{1/(2m)} ≤ √m √(D/n)`. Then only `(log n/n)^m D/n` has to be estimated; it is `≤ (2e)^m` always (Theorem 2) and `≤ 4` for all `m` if `n` is large.
- Taking the coefficients of `Q_k` in a dyadic window makes the second half of Corollary 2 almost immediate (item 1.5).
- **Lemma 3** also follows from Parseval's identity applied to `f(λ)(1+βλ^m)`, `f(λ) = P(λz)`, with `|β| = |a_0|` and a suitable phase, without the Schwarz–Pick lemma (not formalized).
- Theorem 3, upper estimate: for the parts `l` with `m` prime factors, all larger than `(log N)^{1/2-η}`, Rankin's method gives directly the factor `exp(-(m/2)·½ log log N)`; together with `N^{-1/(2m)}`, that comes from Theorem 1, and the inequality between the arithmetic and geometric means this is `1/√2`.
- The inequalities (1) and (2) for `m`-linear forms follow from Lemmas 1 and 2 in the same way as Theorem 1, without Khinchine's inequality.
