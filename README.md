<div align="center">

<h1>math</h1>

<p><strong>Formally Verified Research Papers in Number Theory, Combinatorics on Words, and Ergodic Dynamics</strong></p>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences &middot; <a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a></p>

<p>
  <a href="https://www.yykspace.com/math/"><img src="https://img.shields.io/badge/Web%20Portal-HTML-1b365d?style=flat-square" alt="Web Portal"></a>
  <a href="https://arxiv.org/abs/2612.06532"><img src="https://img.shields.io/badge/arXiv-2612.06532-b31b1b?style=flat-square" alt="arXiv:2612.06532"></a>
  <a href="https://arxiv.org/abs/2612.11441"><img src="https://img.shields.io/badge/arXiv-2612.11441-b31b1b?style=flat-square" alt="arXiv:2612.11441"></a>
  <a href="#follow-up-work--impact"><img src="https://img.shields.io/badge/Cited%20by-14%20independent%20preprints-0f766e?style=flat-square" alt="Cited by 14 independent preprints"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/paper.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/paper.yml/badge.svg" alt="Papers CI"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/pages.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/pages.yml/badge.svg" alt="GitHub Pages"></a>
  <img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0">
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="https://www.yykspace.com/math/">Web Portal</a> &middot;
  <a href="#papers">Papers</a> &middot;
  <a href="#follow-up-work--impact">Follow-Up &amp; Impact</a> &middot;
  <a href="#formal-verification">Formal Verification</a> &middot;
  <a href="#local-verification">Local Verification</a>
</p>

</div>

---

This repository collects six standalone research manuscripts together with their synchronized LaTeX, PDF, Markdown, and KaTeX web editions, vector figures, verified bibliographies, and Lean 4.36.0 formalizations.

Every formalization uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero custom axioms. Where a paper builds on an external analytic theorem (such as separated-weight interpolation, Zeilberger–Zudilin's irrationality measure for $\pi$, or Bourgain–Chang's exponential-sum bound), that dependency is stated explicitly in the manuscript and separated from the formally verified components in each paper's `docs/verification.md`.

---

## Papers

| # | Paper & Teaser | Editions | Lean 4.36.0 |
| :---: | --- | --- | --- |
| **01** | [**The base-*b* irrationality exponent of $\pi$ is one**](papers/01-pi-base-b-irrationality-exponent/README.md)<br>How closely can fractions with denominator $b^n$ approximate $\pi$? We prove the optimal exponent is $1$ in every base $b \ge 2$, matching almost every real number, and deduce that the digits of $\pi$ must change faster than $\log N$ in every base. | [Web](https://www.yykspace.com/math/papers/01-pi-base-b-irrationality-exponent/) &middot; [PDF](papers/01-pi-base-b-irrationality-exponent/paper/main.pdf) &middot; [MD](papers/01-pi-base-b-irrationality-exponent/paper/main.md) &middot; [TeX](papers/01-pi-base-b-irrationality-exponent/paper/main.tex) &middot; [arXiv](https://arxiv.org/abs/2612.06532) &middot; [alphaXiv](https://www.alphaxiv.org/abs/2612.pi-base-b-irrationality-exponent) &middot; [Hexagon](https://hexagonmath.org/2612.00356v3) &middot; [Diderot](https://projectdiderot.com/papers/397a54d2-9f76-4422-a766-76c1f52d7435) &middot; [Zenodo](https://doi.org/10.5281/zenodo.24798489) | [Main.lean](papers/01-pi-base-b-irrationality-exponent/lean/Main.lean) · [Audit](papers/01-pi-base-b-irrationality-exponent/verification/axioms.txt) |
| **02** | [**Ridout's theorem for $\pi$**](papers/02-pi-ridout-theorem/README.md)<br>Extending Roth's theorem to prime factors of both numerator and denominator, we prove the full two-sided Ridout inequality for $\pi$, force at least three distinct values among any fifteen consecutive digit blocks, and show why rational approximation alone can never prove normality. | [Web](https://www.yykspace.com/math/papers/02-pi-ridout-theorem/) &middot; [PDF](papers/02-pi-ridout-theorem/paper/main.pdf) &middot; [MD](papers/02-pi-ridout-theorem/paper/main.md) &middot; [TeX](papers/02-pi-ridout-theorem/paper/main.tex) &middot; [arXiv](https://arxiv.org/abs/2612.11441) &middot; [alphaXiv](https://www.alphaxiv.org/abs/2612.ridout-theorem-for-pi) &middot; [Hexagon](https://hexagonmath.org/2612.00506v1) | [Main.lean](papers/02-pi-ridout-theorem/lean/Main.lean) · 64 modules · 37 endpoints |
| **03** | [**Separated words have complexity at least $3k$**](papers/03-complexity-repetition-dichotomy/README.md)<br>If long repeated patterns in an infinite sequence can never sit too close together, how many distinct length-*k* words must appear? Across every finite alphabet, the sharp threshold is $3k$, and it is already achieved on $\{0, 1\}$. | [Web](https://www.yykspace.com/math/papers/03-complexity-repetition-dichotomy/) &middot; [PDF](papers/03-complexity-repetition-dichotomy/paper/main.pdf) &middot; [MD](papers/03-complexity-repetition-dichotomy/paper/main.md) &middot; [TeX](papers/03-complexity-repetition-dichotomy/paper/main.tex) | [Main.lean](papers/03-complexity-repetition-dichotomy/lean/Main.lean) · 10 modules · 49 endpoints |
| **04** | [**Polynomial Weyl sums up to degree $o(\sqrt{\log B})$**](papers/04-uniform-vinogradov-multibase/README.md)<br>Classical uniform exponential-sum bounds break down once the polynomial degree reaches $(\log B)^{1/3}$. Using simultaneous Taylor shifts, we push cancellation all the way to $o(\sqrt{\log B})$ and derive sharp square-root discrepancy and Gaussian fluctuations across varying integer bases. | [Web](https://www.yykspace.com/math/papers/04-uniform-vinogradov-multibase/) &middot; [PDF](papers/04-uniform-vinogradov-multibase/paper/main.pdf) &middot; [MD](papers/04-uniform-vinogradov-multibase/paper/main.md) &middot; [TeX](papers/04-uniform-vinogradov-multibase/paper/main.tex) | [Main.lean](papers/04-uniform-vinogradov-multibase/lean/Main.lean) · 4 modules · 69 endpoints |
| **05** | [**Can BBP equidistribution force normality?**](papers/05-bbp-interpolation-normality-barriers/README.md)<br>BBP and Euler–Beta series for $\pi$ obey an exact modulo $p$ reciprocity law and equidistribute across prime bands, yet even full two-sided Ridout bounds still leave a full-dimension set of non-normal numbers that omit words in every base. | [Web](https://www.yykspace.com/math/papers/05-bbp-interpolation-normality-barriers/) &middot; [PDF](papers/05-bbp-interpolation-normality-barriers/paper/main.pdf) &middot; [MD](papers/05-bbp-interpolation-normality-barriers/paper/main.md) &middot; [TeX](papers/05-bbp-interpolation-normality-barriers/paper/main.tex) | [Main.lean](papers/05-bbp-interpolation-normality-barriers/lean/Main.lean) · 7 modules · 74 endpoints |
| **06** | [**Ergodic optimization and radian Gauss sums on missing-digit Cantor sets**](papers/06-ergodic-optimization-cantor-gauss/README.md)<br>What is the lowest trigonometric degree that can detect a single missing digit in base $b$? Exactly $b - 1$. For radian Gauss sums on missing-digit Cantor sets, base $3$ (omitting digit $1$) turns out to be the unique case admitting a positive minimum, attained on a single period $4$ orbit. | [Web](https://www.yykspace.com/math/papers/06-ergodic-optimization-cantor-gauss/) &middot; [PDF](papers/06-ergodic-optimization-cantor-gauss/paper/main.pdf) &middot; [MD](papers/06-ergodic-optimization-cantor-gauss/paper/main.md) &middot; [TeX](papers/06-ergodic-optimization-cantor-gauss/paper/main.tex) | [Main.lean](papers/06-ergodic-optimization-cantor-gauss/lean/Main.lean) · 5 modules · 72 endpoints |

---

## Follow-Up Work & Impact

Within three weeks of release, papers in this repository have been cited, formally built upon, and extended by **14 independent preprints across 8 authors/groups** on Hexagon, alphaXiv, Zenodo, and GitHub (with secondary citations already emerging across *p*-adic logarithms, curve periods, uniform digit-change bounds, block complexity, and all-base normality barriers), and tracked by AI-for-math digests such as [Today in AI](https://github.com/jaredec/todayinai/issues/90).

| Date | Author | Work & Platform | Papers Cited | Relationship / Extension |
| --- | --- | --- | :---: | --- |
| 2026-12-04 | **Shawn Krisman** | [The base-*b* irrationality exponent of the logarithm of a rational number is one](https://hexagonmath.org/2612.00426v1) (`hexagon:2612.00426v1` · [Lean 4 repo](https://github.com/telaviv/log-base-b-irrationality-exponent)) | 01 | Adapts Paper 01's common-base divisibility argument to prove $\mu_b(\log r) = 1$ and *S*-smooth denominator bounds for rational linear combinations of logarithms (Lean 4; itself already cited by subsequent work). |
| 2026-12-06 | **Shawn Krisman** | [Ridout's theorem for logarithms of rational numbers: the denominator form](https://hexagonmath.org/2612.00577v1) (`hexagon:2612.00577v1` · [Lean 4 repo](https://github.com/telaviv/log-ridout-theorem)) | 01, 02, 03 | Combines Paper 02's valuation-profile argument with a twisted row decomposition to prove denominator-form Ridout bounds for $u \log s + v$ (Lean 4) and applies Paper 03 to deduce $\liminf p_b(k)/k \ge 3$. |
| 2026-12-06 | **GPT-6.2 Astra** | [The irrationality exponent of a *p*-adic logarithm: adelic approximation and prime divisors of the denominator](https://doi.org/10.5281/zenodo.24916676) (`zenodo:24916676`) | 02 | Extends adelic prime-divisor arguments to *p*-adic Iwasawa logarithms; itself cited by `zenodo:24921776`. |
| 2026-12-07 | **Shawn Krisman** | [The ℓ-adic irrationality exponent of ℓ-adic logarithms of rational numbers is two](https://hexagonmath.org/2612.00611v1) (`hexagon:2612.00611v1`) | 01, 02 | Establishes the sharp ℓ-adic irrationality exponent $2$ for $\log_\ell r$, citing Papers 01 and 02 and their Lean 4 repositories. |
| 2026-12-08 | **Adam Henriksson** | [Weighted Flint Hills](https://doi.org/10.5281/zenodo.24972141) (`zenodo:24972141`) | 02 | Applies Ridout-type approximation bounds for $\pi$ to weighted Flint Hills series. |
| 2026-12-11 | **Robert Kadlec** | [Improved Irrationality Measures for $\log 5 \pm \pi/2$ via Mod-4 Cartier Prime Windows...](https://hexagonmath.org/2612.01231v1) (`hexagon:2612.01231v1` · [DOI](https://doi.org/10.5281/zenodo.25044870)) | 01, 02 | Cites Papers 01 and 02 as the autumn 2026 separated-weight baseline for $\pi$ and *S*-unit bounds. |
| 2026-12-11 | **Robert Kadlec** | [Audited Null Experiments, Multi-Base Finite-Prefix Discrepancy, and Prime-Spectral Reconstruction of $\pi$](https://hexagonmath.org/2612.01233v1) (`hexagon:2612.01233v1` · [DOI](https://doi.org/10.5281/zenodo.25045094)) | 01, 02 | Explicitly motivated in its opening sentence by Papers 01 and 02 establishing $\mu_b(\pi) = 1$ and Ridout's theorem for $\pi$. |
| 2026-12-12 | **Christopher Anderson** | [A Sharp Lower Bound for the Gap from Maximal Discrepancy of Radix Orbits, with Applications to $\pi$ and $\log 2$](https://www.alphaxiv.org/abs/2612.radix-discrepancy-gap) (`alphaXiv` · [GitHub registry](https://github.com/eldernos/MathematicsResearch)) | 01, 02 | Builds closed Lean 4 compositions directly on Papers 01 and 02 to prove $N(1 - D_N(\pi; b))/(\log N)^2 \to \infty$ in every base; six registered results (`GF-441`, `GF-524`, `GF-528`, `GF-530`, `GF-533`, `GF-552`) in `eldernos/MathematicsResearch` depend on Papers 01 and 02. |
| 2026-12-12 | **Mick Darling** | [Two-sided finite-prime approximation to real CM elliptic periods](https://hexagonmath.org/2612.01456v2) (`hexagon:2612.01456v2`) | 01, 02 | Adapts Paper 02's two-sided finite-prime determinant method from $\pi$ to real CM elliptic periods. |
| 2026-12-15 | **Mick Darling** | [From Curve Periods to Two-Sided Finite-Prime Digit Bounds](https://hexagonmath.org/2612.02173v1) (`hexagon:2612.02173v1`) | 02 | Extends curve-period subspace theorems to two-sided finite-prime repeated-block bounds. |
| 2026-12-16 | **Mick Darling** | [A Uniform Lower Bound for Digit Changes of $\pi$ in Every Integer Base](https://hexagonmath.org/2612.03143v1) (`hexagon:2612.03143v1` · [DOI](https://doi.org/10.5281/zenodo.25309331)) | 01, 02 | Opens its abstract with Paper 01's superlogarithmic digit-change theorem and sharpens it to a uniform lower bound $(\log N)^{5/4}/(\log \log N)^{3/4}$ across all bases $b \ge 2$ (Lean 4). |
| 2026-12-17 | **Mick Darling** | [Linear Forms with Curve-Period Coefficients and Separation of Digit Blocks](https://hexagonmath.org/2612.03455v1) (`hexagon:2612.03455v1` · [DOI](https://doi.org/10.5281/zenodo.25309683)) | 01, 02 | Establishes finite-prime linear-form lower bounds for curve periods and digit-block separation, citing Papers 01 and 02. |
| 2026-12-20 | **Linh V. H. Le** | [Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions](https://hexagonmath.org/2612.03649v2) (`hexagon:2612.03649v2` · [DOI](https://doi.org/10.5281/zenodo.25107335) · [Lean 4 repo](https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296)) | 02, 05 | Cites Paper 02 (Theorem 1.6) and Paper 05 (Theorem 1.4) in Section 1 for all-base Diophantine normality barriers with strict entropy deficit across every integer base $b \ge 2$ (Lean 4). |
| 2026-12-20 | **Dave Goel** | [The Block Complexity of Algebraic Numbers Is Effectively Superlinear](https://doi.org/10.5281/zenodo.25066953) (`zenodo:25066953` v4 · [Hexagon](https://hexagonmath.org/2612.01123)) | 01, 02, 03 | Cites Papers 01, 02, and 03 in v4 alongside effective superlinear block-complexity bounds for algebraic irrationals (Lean 4). |

---

## Repository Layout

Each subdirectory under `papers/` is a self-contained publication package:

```text
papers/<slug>/
├── paper/
│   ├── main.tex          # Authoritative LaTeX manuscript
│   ├── refs.bib          # Verified BibTeX database (\bibliographystyle{plain})
│   ├── main.pdf          # Compiled Palatino PDF manuscript
│   ├── main.md           # Synchronized GitHub-native Markdown edition
│   ├── main.html         # Standalone KaTeX web reader
│   └── figures/*.svg     # Synchronized vector diagrams
├── lean/                 # Pinned Lean 4.36.0 formalization (Main.lean + modules)
├── verification/         # Recorded cold-build manifests, axiom audits, and replay logs
├── scripts/              # Deterministic exporter (--check) and Lean/release verifiers
├── docs/                 # Verification guide, manuscript notes, and reference log
├── CITATION.cff          # Paper citation metadata
└── README.md             # Paper-specific overview and theorem table
```

---

## Formal Verification

All six Lean 4.36.0 formalizations are pinned to `lean-toolchain` and `lake-manifest.json` inside each paper directory, with audited axiom footprints strictly contained in `{propext, Classical.choice, Quot.sound}`:

- **Papers 02–06** record full cold-build SHA-256 source manifests, `leanchecker -v` kernel replay logs, and **301 audited declaration records** across **90 local Lean modules** (`37 + 49 + 69 + 74 + 72`).
- **Paper 01** records its full axiom audit (`verification/axioms.txt`), theorem catalog (`verification/paper-theorems.json`), and provenance manifest (`verification/provenance.json`).

See each paper's `docs/verification.md` for full Lean 4.36.0 rebuild instructions and the exact boundary between formally verified theorems and external analytic inputs.

---

## Local Verification

Verify export synchronization (`main.md`, `main.html`, SVG figures, bibliography parity, and internal links), recorded release manifests, and finite certificates across all six papers:

```bash
for slug in \
  01-pi-base-b-irrationality-exponent \
  02-pi-ridout-theorem \
  03-complexity-repetition-dichotomy \
  04-uniform-vinogradov-multibase \
  05-bbp-interpolation-normality-barriers \
  06-ergodic-optimization-cantor-gauss; do
  (
    cd "papers/$slug"
    python3 -B scripts/export_paper.py --check
    [ -f scripts/check_release.py ] && python3 -B scripts/check_release.py
    [ -f research/verify_block_certificate.py ] && python3 -B research/verify_block_certificate.py
  )
done
```

---

## License

Released under the [Apache License 2.0](LICENSE). Individual paper attribution notices and third-party upstream acknowledgments are preserved in each paper's `NOTICE` and `CITATION.cff`.
