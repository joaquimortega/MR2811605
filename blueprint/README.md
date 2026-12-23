# Blueprint: MR2811605

A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, K. Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2) 174 (2011), 485–497.
Source: `literature/10.4007_annals.2011.174.1.13.pdf` (authoritative). `literature/bohi20.tex` is an earlier version; it was compared in full with the PDF (differences in NOTEBOOK.md, section 3).
The statements are in the `.lean` files; the documents `Mx_*.md` give the proofs as planned before the implementation, and their last section says where the Lean proof differs.

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M0 | `Defs.lean`, `Polydisc.lean` | definitions; norms on the polydisc | – |
| M1 | `Polar.lean` | Section 2, inequality (13) of Harris | M0 |
| M2 | `Blei.lean` | Lemma 1 | – |
| M3 | `HardyLittlewood.lean`, `Bayart.lean` | Lemma 2 | M0 |
| M4 | `MainTheorem.lean`, `Multilinear.lean` | Theorem 1, Corollary 1, (6)–(8); (1), (2) | M0–M3 |
| M5 | `BohrRadius.lean`, `BohrRadiusLower.lean` | Lemma 3, Theorem 2, (9) left, `b(n) ≥ 1/√2 + o(1)`, [16, Th. 2.2] | M0, M4 |
| M6 | `RandomSigns.lean`, `RandomPolynomials.lean` | (9) right, (10), remark after (8), optimality of the exponent in (3) | M0, M4, M5 |
| M7 | `BohrCorrespondence.lean` | "following Bohr, we set z_j = p_j^{-s}" | M0, Tau Ceti `Fourier.Kronecker` |
| M8 | `SmoothNumbers.lean` | counting for Theorem 3 | Tau Ceti `Chebyshev.Mertens.Basic` |
| M9 | `LogScale.lean`, `SidonUpper.lean` | Theorem 3, upper estimate | M4 (general σ), M7, M8 |
| M10 | `SidonLower.lean` | Theorem 3, lower estimate; Theorem 3 | M6 (`RandomSigns`), M7, M8, M9 |
| M11 | `PartialSums.lean` | Lemma 4 | Defs |
| M12 | `Corollary2.lean` | Corollary 2 | M7, M10, M11 |

All results that the paper quotes and uses are proved; there are no hypotheses from the literature.
Notation in the documents: `L(x) = √(log x log log x)` (`logScale`); `‖P‖ = supNorm P`; `p = 2m/(m+1)`; `D = binom(n+m-1, m)`.

The reviews in `reviews/` refer to the first version of the statements and of these documents (tag `scaffold`). Their findings have been applied: the superfluous hypotheses are gone, items 4 and 5 of section 1 of `NOTEBOOK.md` have been rewritten, and the proofs that the referees found in Lean are now part of the library. The scratch files that the reviews mention are not in the repository.
Two statements were added after the reviews: `exists_rpow_le_pow_mul_sidonConst` and `exists_mul_supNorm_lt_of_lt`.
