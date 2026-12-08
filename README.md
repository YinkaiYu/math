<div align="center">

<h1>math</h1>

<p><strong>Formally Verified Research Papers in Number Theory, Combinatorics on Words, and Ergodic Dynamics</strong></p>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences &middot; <a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a></p>

<p>
  <a href="https://www.yykspace.com/math/"><img src="https://img.shields.io/badge/Web%20Portal-HTML-1b365d?style=flat-square" alt="Web Portal"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/paper.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/paper.yml/badge.svg" alt="Papers CI"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/pages.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/pages.yml/badge.svg" alt="GitHub Pages"></a>
  <img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0">
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="https://www.yykspace.com/math/">Web Portal</a> &middot;
  <a href="#papers">Papers</a> &middot;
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

## Follow-Up Work

Papers in this repository have been cited and extended in subsequent formally verified preprints:

- **Shawn Krisman**, [The base-*b* irrationality exponent of the logarithm of a rational number is one](https://hexagonmath.org/2612.00426v1) (`hexagon:2612.00426v1`, December 2026) — combines Paper 01's common-base divisibility method with moving-centre interpolation to prove $\mu_b(\log r) = 1$ and *S*-smooth denominator bounds for nonzero rational linear combinations of logarithms of positive rationals, formalized in Lean 4.
- **Shawn Krisman**, [Ridout's theorem for logarithms of rational numbers: the denominator form](https://hexagonmath.org/2612.00577v1) (`hexagon:2612.00577v1`, December 2026) — cites Papers 01, 02, and 03: combines Paper 02's valuation-profile argument with a twisted row decomposition to prove the denominator half of Ridout's theorem for $u \log s + v$ (formalized in Lean 4), derives the fifteen-block digit obstruction, and applies Paper 03 to deduce $\liminf p_b(k)/k \ge 3$ in every integer base $b \ge 2$.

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
