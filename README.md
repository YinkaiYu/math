<div align="center">

<h1>math</h1>

<p><strong>Formally Verified Research Papers in Number Theory, Combinatorics on Words, and Ergodic Dynamics</strong></p>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences &middot; <a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a></p>

<p>
  <a href="https://www.yykspace.com/math/"><img src="https://img.shields.io/badge/Online%20Portal-EN%20%2F%20%E4%B8%AD%E6%96%87-1b365d?style=flat-square" alt="Online Bilingual Portal"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/paper.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/paper.yml/badge.svg" alt="Papers CI"></a>
  <a href="https://github.com/YinkaiYu/math/actions/workflows/pages.yml"><img src="https://github.com/YinkaiYu/math/actions/workflows/pages.yml/badge.svg" alt="GitHub Pages"></a>
  <img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0">
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="https://www.yykspace.com/math/">Interactive Bilingual Portal</a> &middot;
  <a href="#papers">Papers</a> &middot;
  <a href="#formal-verification">Formal Verification</a> &middot;
  <a href="#local-verification">Local Verification</a>
</p>

</div>

---

This repository collects six standalone research manuscripts together with their synchronized LaTeX, PDF, Markdown, and bilingual KaTeX web editions, vector figures, verified bibliographies, and Lean 4.36.0 formalizations.

Every formalization uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero custom axioms. Where a paper builds on an external analytic theorem (such as separated-weight interpolation, Zeilberger–Zudilin's irrationality measure for $\pi$, or Bourgain–Chang's exponential-sum bound), that dependency is stated explicitly in the manuscript and separated from the formally verified components in each paper's `docs/verification.md`.

---

## Papers

| # | Paper & Core Contribution | Editions | Lean 4.36.0 |
| :---: | --- | --- | --- |
| **01** | [**The base-$b$ irrationality exponent of $\pi$ is one**](papers/01-pi-base-b-irrationality-exponent/README.md)<br>Proves $\mu_b(\pi) = 1$ for every integer base $b \ge 2$, uniform $S$-smooth denominator bounds, unbounded greatest prime factors of convergent denominators, and superlogarithmic base-$b$ digit changes. | [Web](https://www.yykspace.com/math/papers/01-pi-base-b-irrationality-exponent/) &middot; [PDF](papers/01-pi-base-b-irrationality-exponent/paper/main.pdf) &middot; [MD](papers/01-pi-base-b-irrationality-exponent/paper/main.md) &middot; [TeX](papers/01-pi-base-b-irrationality-exponent/paper/main.tex) | [Main.lean](papers/01-pi-base-b-irrationality-exponent/lean/Main.lean) · [Audit](papers/01-pi-base-b-irrationality-exponent/verification/axioms.txt) |
| **02** | [**Ridout's theorem for $\pi$**](papers/02-pi-ridout-theorem/README.md)<br>Establishes the full two-sided Ridout inequality for $\pi$ across arbitrary finite prime sets $P, D$, proves $\limsup p_b(k)/k \ge 2$ and fifteen-block template obstructions, and constructs a measure-theoretic barrier before normality. | [Web](https://www.yykspace.com/math/papers/02-pi-ridout-theorem/) &middot; [PDF](papers/02-pi-ridout-theorem/paper/main.pdf) &middot; [MD](papers/02-pi-ridout-theorem/paper/main.md) &middot; [TeX](papers/02-pi-ridout-theorem/paper/main.tex) | [Main.lean](papers/02-pi-ridout-theorem/lean/Main.lean) · 64 modules · 37 endpoints |
| **03** | [**The Complexity Threshold Three for Separated Words**](papers/03-complexity-repetition-dichotomy/README.md)<br>Proves that every aperiodic separated word over any finite alphabet satisfies $\liminf_{k\to\infty} p_w(k)/k \ge 3$ via strongly connected Rauzy-graph contraction, constructs a sharp binary signed-separated witness attaining $3$, and establishes superlogarithmic Hamming divergence from low-complexity and substitution families plus an all-degree Rudin–Shapiro rank obstruction. | [Web](https://www.yykspace.com/math/papers/03-complexity-repetition-dichotomy/) &middot; [PDF](papers/03-complexity-repetition-dichotomy/paper/main.pdf) &middot; [MD](papers/03-complexity-repetition-dichotomy/paper/main.md) &middot; [TeX](papers/03-complexity-repetition-dichotomy/paper/main.tex) | [Main.lean](papers/03-complexity-repetition-dichotomy/lean/Main.lean) · 10 modules · 49 endpoints |
| **04** | [**Uniform Polynomial Weyl Sums and Multi-Base Equidistribution**](papers/04-uniform-vinogradov-multibase/README.md)<br>Combines uniform-in-degree Vinogradov congruencing with simultaneous high-Taylor Diophantine separation to obtain polynomial Weyl cancellation up to $d = o(\sqrt{\log B})$, yielding varying-base $O(N^{-1/2})$ expected discrepancy, complex Gaussian CLT moments, and simultaneous fine/coarse word laws. | [Web](https://www.yykspace.com/math/papers/04-uniform-vinogradov-multibase/) &middot; [PDF](papers/04-uniform-vinogradov-multibase/paper/main.pdf) &middot; [MD](papers/04-uniform-vinogradov-multibase/paper/main.md) &middot; [TeX](papers/04-uniform-vinogradov-multibase/paper/main.tex) | [Main.lean](papers/04-uniform-vinogradov-multibase/lean/Main.lean) · 4 modules · 69 endpoints |
| **05** | [**BBP Prime Equidistribution and Barriers to Normality**](papers/05-bbp-interpolation-normality-barriers/README.md)<br>Establishes complete multi-scale mod-$p$ CRT reciprocity for Euler–Beta heads of $\pi$, cross-base prime-band equidistribution, finite hexadecimal BBP zero-relation residue laws, and a Hausdorff-dimension-one simultaneous all-base barrier intersecting `BadlyApprox`, Two-Sided Ridout, and deterministic omitted-word sets. | [Web](https://www.yykspace.com/math/papers/05-bbp-interpolation-normality-barriers/) &middot; [PDF](papers/05-bbp-interpolation-normality-barriers/paper/main.pdf) &middot; [MD](papers/05-bbp-interpolation-normality-barriers/paper/main.md) &middot; [TeX](papers/05-bbp-interpolation-normality-barriers/paper/main.tex) | [Main.lean](papers/05-bbp-interpolation-normality-barriers/lean/Main.lean) · 7 modules · 74 endpoints |
| **06** | [**Ergodic Optimization and Radian Gauss Sums on Missing-Digit Cantor Sets**](papers/06-ergodic-optimization-cantor-gauss/README.md)<br>Determines the exact strict coboundary bandwidth $b - 1$ for missing-digit Cantor sets, proves unique period-four minimization of radian Gauss sums on $\mathcal{C}_3(1)$ across $q \in [0.718, 0.724]$ via certified Bernstein polynomials, classifies $(3,1)$ as the unique positive base-digit pair, and analyzes modular-reduction and natural-boundary obstructions. | [Web](https://www.yykspace.com/math/papers/06-ergodic-optimization-cantor-gauss/) &middot; [PDF](papers/06-ergodic-optimization-cantor-gauss/paper/main.pdf) &middot; [MD](papers/06-ergodic-optimization-cantor-gauss/paper/main.md) &middot; [TeX](papers/06-ergodic-optimization-cantor-gauss/paper/main.tex) | [Main.lean](papers/06-ergodic-optimization-cantor-gauss/lean/Main.lean) · 5 modules · 72 endpoints |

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
│   ├── main.html         # Standalone bilingual (EN / 中文) KaTeX reader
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
