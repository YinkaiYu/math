<div align="center">

<h1>Separated words have complexity at least 3<em>k</em></h1>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences</p>

<p>
  <a href="paper/main.html"><img src="https://img.shields.io/badge/Web%20Reader-HTML-1b365d?style=flat-square" alt="Web Reader"></a>
  <a href="#follow-up-work--impact"><img src="https://img.shields.io/badge/Cited%20by-2%20independent%20preprints-0f766e?style=flat-square" alt="Cited by 2 independent preprints"></a>
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/Manuscript-PDF%20(23%20pp.)-7a1f3d?style=flat-square" alt="PDF Manuscript"></a>
  <a href="lean/Main.lean"><img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="paper/main.html">Interactive Web Edition</a> &middot;
  <a href="paper/main.pdf">Download PDF</a> &middot;
  <a href="paper/main.md">Markdown Edition</a> &middot;
  <a href="paper/main.tex">LaTeX Source</a> &middot;
  <a href="lean/Main.lean">Lean 4 Entry Point</a>
</p>

</div>

---

Every aperiodic infinite word over a finite alphabet obeying $L \le (j - i) + o(j)$ for matching factors $w[i,i+L) = w[j,j+L)$ satisfies $\liminf_{k\to\infty} p_w(k)/k \ge 3$, and the threshold $3$ is already exact over $\{0,1\}$.

## Main Results

| Paper Statement | Summary | Lean Declaration (`lean/Main.lean`) |
| --- | --- | --- |
| [**Theorem 1.1**](paper/main.md#theorem-1-1) | Threshold $\liminf_{k\to\infty} p_w(k)/k \ge 3$ for separated words, smooth Ridout expansions (unconditional for algebraic irrationals; conditional for $\pi$), and $\Delta d_{x,2}$ | `ComplexityThreshold.liminf_complexity_ge_three`, `liminf_complexity_ge_three_digit`, `liminf_complexity_ge_three_binDiff` |
| [**Theorem 1.2**](paper/main.md#theorem-1-2) | Binary sharpness ($3$) via Thue--Morse and its $0001/0011$ signed-separated morphic image | `ComplexityThreshold.complexity_tm_two_pow_add_one`, `sharpWord_signedSeparated`, `sharpWord_complexity_upper` |
| [**Theorem 1.3**](paper/main.md#theorem-1-3) | $\Omega(\log N)$ Hamming divergence from Rote / $2k+A$, episturmian, $243/243$ $2$-uniform, Leech, Chacon, Tribonacci, fixed $(k,D)$ PTM ($k \ge D \ge 2$ or $(2,3)$), and Baum--Sweet; plus i.o. disagreement with $6{,}557/6{,}561$ $3$-uniform fixed points | `ComplexityThreshold.uniform_rote_hamming`, `uniform_episturmian_hamming`, `complete_243_uniform_hamming`, `threeUniform_6557_exclusion`, `leech_uniform_hamming`, `ptm_ge_uniform_hamming`, `ptm_2_3_uniform_hamming`, `baumSweet_hamming`, `chacon_hamming`, `tribonacci_hamming` |
| [**Theorem 1.4**](paper/main.md#theorem-1-4) | Full column rank over $\mathbb{Q}$ of all $(2g+1) \times (g+1)$ half-block Rudin--Shapiro matrices | `ComplexityThreshold.rs_matrix_injective`, `rs_block_matrix_injective` |
| [**Proposition 1.5**](paper/main.md#proposition-1-5) | Quadratic complexity $\Theta(k^2)$ and separation for a comma-free Hall-block plus $2$-adic ruler ternary word | `ComplexityThreshold.complexity_hall_upper`, `nr_complexity_quadratic` |

All 49 audited declarations in [lean/Main.lean](lean/Main.lean) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), recorded in [verification/axioms.log](verification/axioms.log) and kernel-replayed from cold state across all 10 local modules in [verification/manifest.json](verification/manifest.json).

<p align="center">
  <a href="paper/figures/complexity-threshold.svg">
    <img src="paper/figures/complexity-threshold.svg" alt="Complexity threshold three and surplus-two Rauzy contraction" width="760">
  </a>
</p>

## Follow-Up Work & Impact

- **Shawn Krisman**, [Ridout's theorem for logarithms of rational numbers: the denominator form](https://hexagonmath.org/2612.00577v1) (`hexagon:2612.00577v1`, 2026-12-06 · [Lean 4 repo](https://github.com/telaviv/log-ridout-theorem)) — applies Theorem 1.1 of this paper to deduce $\liminf p_b(k)/k \ge 3$ in every integer base $b \ge 2$ for rational linear combinations of logarithms $u \log s + v$ (Lean 4).
- **Dave Goel**, [The Block Complexity of Algebraic Numbers Is Effectively Superlinear](https://doi.org/10.5281/zenodo.25066953) (`zenodo:25066953` v4, 2026-12-20 · [Hexagon](https://hexagonmath.org/2612.01123)) — cites this paper alongside `arXiv:2612.06532` and `arXiv:2612.11441` on separated words and the sharp $3k$ base-*b* complexity threshold (Lean 4).

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                          # 23-page Palatino LaTeX manuscript
│   ├── main.pdf                          # Compiled PDF edition
│   ├── main.md                           # Synchronized GitHub Markdown edition
│   ├── main.html                         # Interactive KaTeX web reader
│   ├── refs.bib                          # Crossref/arXiv-verified BibTeX database (34 entries)
│   └── figures/complexity-threshold.svg  # Synchronized vector overview diagram
├── lean/
│   ├── Main.lean                         # Top-level axiom audit (49 exports)
│   └── *.lean                            # 9 verified Lean 4.36.0 development modules
├── verification/
│   ├── manifest.json                     # Cold build + replay hashes and axiom map
│   ├── axioms.log                        # Recorded #print axioms transcript
│   ├── build.log                         # Cold build log
│   └── replay.log                        # Kernel replay transcript (10 modules)
├── scripts/
│   ├── export_paper.py                   # Deterministic SVG / Markdown / HTML generator & checker
│   ├── paper_zh.py                       # Chinese translation table for HTML export
│   ├── check_release.py                  # Hash, replay, and axiom log verifier
│   └── verify.py                         # Cold Lean 4.36.0 rebuild and kernel replay harness
└── docs/
    ├── manuscript.md                     # Section and export overview
    ├── verification.md                   # Lean reproduction and endpoint mapping
    └── references.md                     # Verified bibliography log (34 entries)
```

## Verification

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

See [docs/README.md](docs/README.md) for the complete documentation index.
