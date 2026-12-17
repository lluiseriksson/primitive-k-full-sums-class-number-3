# Primitive k-full sums in imaginary quadratic rings of class number three

**Lluis Eriksson**

[![CI](https://github.com/lluiseriksson/primitive-k-full-sums-class-number-3/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/primitive-k-full-sums-class-number-3/actions/workflows/ci.yml)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Statement concordance](STATEMENT_CONCORDANCE.md) · [Search results](verify/results.txt) · [Lean audit](verify/axioms.txt) · [Endpoints](verify/endpoints.txt) · [Manifest](SHA256SUMS)

## Result

Let \(X+Y+Z=0\) with nonzero algebraic integers, \((X)+(Y)=\mathcal O_K\), and every positive prime ideal order at least \(k\). Put \(M=\max(|X|,|Y|,|Z|)\).

**Assuming (S), there are no primitive triples at any height for \(k\ge6\)** in all five fields. At \(k=5\), the same assumption excludes every triple containing a unit. **Two unit entries are impossible unconditionally for every \(k\ge2\)**.

The two search columns give unconditional inclusive upper limits on \(M\) with zero primitive solutions for \(k\ge5\). The larger window requires a unit entry. The general exponent equals the order-six binary upper exponent from the directed comparison.

| \(D\) | General search | Unit search | Exact conditional upper bound on \(\log M\) at five | Binary upper bound at five |
|---:|---:|---:|---:|---:|
| −23 | \(2^{31}\) | \(2^{34}\) | 15545692167/358180196 | \(2^{63}\) |
| −31 | \(2^{33}\) | \(2^{36}\) | 4087905810/89545049 | \(2^{66}\) |
| −59 | \(2^{36}\) | \(2^{41}\) | 4522302222/89545049 | \(2^{73}\) |
| −83 | \(2^{38}\) | \(2^{43}\) | 110527485/2082443 | \(2^{77}\) |
| −107 | \(2^{39}\) | \(2^{45}\) | 19696495641/358180196 | \(2^{80}\) |

**The remaining order-five problem is open.** Under (S) all three terms would have modulus greater than one, and \(M\) would lie strictly above the general search limit and strictly below the exponential of the displayed rational comparison. Six is the first order covered by these general comparisons and windows. This gives no optimality claim over other methods.

## Main checks

* Proposition 2.1 and [the Lean quotient](H3/Quotient.lean) give the cyclic group of order three. The proof reduces arbitrary nonzero ideals, proves an isomorphism with addition modulo three and shows every class is a square. [Cyclic.lean](H3/Cyclic.lean) proves the weighted congruence criterion and the opposite signs on conjugates. The class assertions use no spectral or computational hypothesis.
* Each search node retains a generator of \(I Q^j\) with \(j\) the least nonnegative residue of \(-c(I)\). Crossing three divides by the certified generator of \(Q^3\). All three classes can be extended. A separate count by rational prime checks the principal multiplicities.
* Across the five general searches, 727,172 canonical generators gave 5,626,876,793 probes and 136,552 exact sums. All failed comaximality. The unit windows gave 3,058,597 generators and 6,117,194 probes with zero exact sums. The two sets of windows overlap.
* The 150 audited Lean theorems use Init and local modules. The all-height implications take the analytic bounds and computational exclusions as premises. The [concordance](STATEMENT_CONCORDANCE.md) gives the verification boundary.
* Appendix A quotes [E] Theorems 2.1 and 3.3 and Lemma 2.2 and gives a line-by-line derivation of (S). The source is an **unrefereed external preprint**. The three statements were compared with the complete source matching the first digest in [foundations.sha256](verify/foundations.sha256). Replay checks the statement digest offline. To repeat the edition comparison, supply the path to the [pinned source](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex) as the argument to checks/check_quotations.py.

## Reproduction

Run the following command at the package root.

    bash verify/replay.sh

Replay verifies the manifest, makes a clean temporary copy, builds Lean with warnings fatal, compares the full audit and endpoint reports, runs 44 tests and all ten C++20 searches, checks the independent symbolic calculation and rebuilds the paper with three pdfLaTeX passes. It requires a clean final TeX log, matching title and author, and a byte-identical PDF.

The reference tools are Lean 4.36.0, GNU C++ 13.3 with 128-bit integer support, Python 3.12.3, pytest 9.2.0, SymPy 1.14.0, mpmath 1.3.0, GNU core utilities, Poppler and TeX Live 2023 with Latin Modern, booktabs and microtype. Matching PDF bytes requires compatible TeX and font files.

The manifest covers all shipped files except itself. Replay removes its temporary files on exit.

## Continuous integration

The GitHub Actions workflow builds the Lean library with Lean 4.36.0 and warnings fatal, replays the axiom audit and endpoint report, checks the manifest and the absence of forbidden Lean tokens, and runs the test suite and the independent symbolic checker.

## License

MIT. Copyright (c) 2026 Lluis Eriksson.
