# Formalization of Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive* (2011)

A Lean 4 / Mathlib formalization of

> A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, K. Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2) **174** (2011), 485–497. MR2811605.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

For a polynomial `P(z) = ∑ a_α z^α` in `n` complex variables, `‖P‖_∞` is its supremum on the polydisc `𝔻ⁿ`. `S(m,n)` is the Sidon constant of the monomials of degree `m`, the least `C` with `∑|a_α| ≤ C‖P‖_∞` for all `m`-homogeneous `P`; `K_n` is the
`n`-dimensional Bohr radius; `S(N)` is the least `C` with `∑_{n≤N}|a_n| ≤ C sup_t|∑_{n≤N} a_n n^{-it}|`; `ℋ^∞` is the space of the bounded analytic functions in `Re s > 0` that are represented by a Dirichlet series in some half-plane.

| Paper | Lean (namespace `BohnenblustHille`) |
|---|---|
| **Theorem 1**: `(∑\|a_α\|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (1+1/(m-1))^{m-1} √m (√2)^{m-1} ‖P‖_∞` for `m`-homogeneous `P`; the same for any finite set of variables | `theorem1`, `bohnenblustHille` |
| The exponent `2m/(m+1)` in (3) cannot be improved | `exists_mul_supNorm_lt_of_lt` |
| **Corollary 1** and (7), (8): upper estimates of `S(m,n)`; it is the unconditional basis constant; `S(1,n) = 1` | `corollary1`, `exists_sidonConst_le_pow_mul`, `sidonConst_le_sqrt_choose`, `sidonConst_eq_unconditionalConst`, `sidonConst_one` |
| Corollary 1 is right up to a factor `c^m`; lower estimate of `S(m,n)` in `n` | `exists_choose_rpow_le_pow_mul_sidonConst`, `exists_rpow_le_pow_mul_sidonConst` |
| **Theorem 2**: `K_n ≥ γ √(log n/n)`; (9), (10): `K_n = b(n)√(log n/n)` with `γ ≤ b(n) ≤ 2`; `K_1 = 1/3` | `theorem2`, `one_third_mul_sqrt_le_bohrRadius`, `bohrRadius_le_two_mul_sqrt`, `formula10`, `bohrRadius_one` |
| `b(n) ≥ 1/√2 + o(1)` | `exists_tendsto_zero_le_bohrRadius_div` |
| Bohr radius and unconditional basis constants ([16, Th. 2.2] of the paper) | `one_div_three_mul_iSup_le_bohrRadius`, `bohrRadius_le_min_one_div_iSup` |
| **Theorem 3**: `S(N) = √N exp((-1/√2+o(1)) √(log N log log N))`, and the two inequalities | `theorem3`, `eventually_dirichletSidon_le`, `eventually_le_dirichletSidon`, `eventually_exists_dirichletSup_le_one` |
| **Corollary 2**: `1/√2` is the supremum of the `c` with `∑\|a_n\| n^{-1/2} exp(c√(log n log log n)) < ∞` for all `∑ a_n n^{-s}` in `ℋ^∞`; absolute convergence on `Re s = 1/2` | `corollary2`, `summable_of_lt`, `exists_not_summable_of_gt`, `summable_norm_mul_rpow_neg_half` |
| **Lemmas 1–4** (Blei, Bayart, F. Wiener, partial sums in `ℋ^∞`) | `blei`, `bayart`, `wiener`, `lemma4` |
| Section 2: the symmetric form of `P`, the inequality (13) of Harris; (14) | `exists_perm_comp_eq_iff`, `polarForm_comp_perm`, `polarForm_diag`, `harris`, `sum_sqrt_sum_classCard_mul_le` |
| (1) and (2), the multilinear inequality; Littlewood's inequality with exponent `4/3` | `bohnenblustHille_multilinear`, `littlewood_four_thirds` |

The definitions are in [`BohnenblustHille/Defs.lean`](BohnenblustHille/Defs.lean).

**No hypotheses from the literature.** Everything that the paper quotes and uses is proved: the lemmas of Blei, Bayart, Wiener and Balasubramanian–Calado–Queffélec, Harris's inequality, the upper estimate of the Bohr radius (Boas–Khavinson), random polynomials,
Bohr's correspondence between Dirichlet polynomials and polynomials, and both parts of de la Bretèche's method for Theorem 3 (smooth numbers, Rankin's method).

**Not formalized** (quoted in the paper for the history, and not used): Bohr's theorem on abscissas of convergence and the solution `T = 1/2` of Bohr's problem; the optimality of the exponents for multilinear forms (`4/3` and (1)); the bounds of `D_m` of Queffélec, (4) and p. 486;
the earlier estimates of the Bohr radius ([15]) and of `S(N)` ([12], [1], with `1/(2√2)`), which are weaker than Theorems 2 and 3; the results on the unit balls of `ℓ^p` ([14]).

## What the formalization found

All numbered statements of the paper are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 11 entries on gaps, clarifications and misprints; the main ones:

- **The remark `b(n) ≥ 1/√2 + o(1)`** after the proof of Theorem 2 (2): the claim is right, but the method as printed, with the trivial estimate (8) in the range `m > log n`, gives only `1/√e`. It is enough to change the range to `m > 2 log n`, or to use Corollary 1 for all `m`.
- **Corollary 2, second half** (5): the interference of the different Dirichlet polynomials is not controlled by the reason that is given; with coefficients in disjoint dyadic windows there is no interference.
- **Theorem 2** (1): the sums over `m > 1` must be over `m ≥ 1`.

A corrected version of the paper is [`fixed/bohnenblust_hille_fixed.pdf`](fixed/bohnenblust_hille_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 40 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`BohnenblustHilleChallenge.lean`](BohnenblustHilleChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (6721 lines, 19 files) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.3.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build BohnenblustHille
```

## Repository

| Path | Content |
|---|---|
| `BohnenblustHille/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `BohnenblustHilleChallenge.lean`, `BohnenblustHilleSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | gaps, clarifications, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents (which also found many of the proofs), implementation by Claude Sonnet 5.6. License: Apache-2.0.
