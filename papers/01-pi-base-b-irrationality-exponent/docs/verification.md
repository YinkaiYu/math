# Verification guide

## Checks by type of change

| Change | Required checks |
| --- | --- |
| Manuscript or bibliography (`paper/`) | Verify every `\cite` key matches [paper/refs.bib](../paper/refs.bib), rebuild with `latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex` from `paper/`, inspect `main.log` and `main.blg` for zero errors, zero BibTeX warnings (`warning$ -- 0`), zero undefined citations/references, and visually inspect rendered PDF pages. |
| Synchronized web and Markdown exports | Run `python scripts/export_paper.py` followed by `python scripts/export_paper.py --check` from the repository root to verify exact synchronization across [paper/figures/parameter-wedge.svg](../paper/figures/parameter-wedge.svg), [paper/main.md](../paper/main.md), [paper/main.html](../paper/main.html), all 27 BibTeX keys, [docs/references.md](references.md), and all relative repository links. |
| Lean source (`lean/`) | Inspect [Main.lean](../lean/Main.lean) and its imports, rebuild the full import closure of Main from source in Linux or WSL using `bash scripts/check.sh --jobs 2` (or `python3 scripts/verify.py /path/to/mathlib --jobs 2`), and verify [axioms.txt](../verification/axioms.txt) records only `propext`, `Classical.choice`, and `Quot.sound`. |
| Upstream adaptation (`lean/OAI/`) | Compare against pinned upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`, update [upstream-changes.tsv](../verification/upstream-changes.tsv) and [provenance.json](../verification/provenance.json), and re-run the Lean verification suite. |
| CI workflows and metadata (`.github/`, `CITATION.cff`, `docs/`, `README.md`) | Validate YAML syntax cleanly (`yaml.safe_load`) and confirm all Markdown links pass `python scripts/export_paper.py --check`. |

## Paper-to-Lean coverage

Import [Main.lean](../lean/Main.lean) to obtain the statements below. The [audit manifest](../verification/paper-theorems.json) gives their fully qualified names in paper order. The build checks the transitive axioms of every listed declaration and records the result in [axioms.txt](../verification/axioms.txt).

| Paper | Lean statement | What to inspect |
| --- | --- | --- |
| Introduction | `pi_orbit_log_tendsto_zero`, `pi_exponent_eq_one_add_orbit_limsup` | Distance from the orbit of π to the nearest integer, using rounding. The general identity for an arbitrary irrational real also appears as `extendedExponent_eq_one_add_orbit_limsup`, allowing an infinite exponent. The audit checks agreement with the real supremum when bounded and the value +∞ when unbounded. |
| Theorem 1.1 | `base_exponent`, `power_bound` | The supremum of the approximation exponents equals one for every integer base at least two. The bound holds eventually for every integer numerator. |
| Theorem 1.2 | `prime_support_bound`, `smooth_bound` | Denominators supported on any fixed finite set of primes, and the finite-generator version. |
| Corollary 1.3 | `greatest_prime_tendsto`, `convergent_greatest_prime_tendsto` | Every positive δ is allowed. The specialization uses the reduced denominator of Mathlib's `Real.pi.convergent k` and `Nat.maxPrimeFac`, including the convention at one. |
| Corollary 1.4 | `pi_no_constant_digit_block`, `pi_change_density`, `pi_other_digit_density`, `pi_binary_digit_density` | Index zero denotes the first fractional digit. `fractionalDigit_eq_digits` identifies the floor-difference formula with Mathlib's digits of the fractional part. The change count includes the comparison between digits N and N+1. |
| Theorem 2.1 | `separated_weight_interpolation` | The successive thresholds precede the choice of arbitrary complex centers. The divisibility step depends only on the two weight vectors. The target prescribes every coefficient of weight strictly below the height. |
| Lemma 2.2 | `simplex_asymptotics` | Both normalized counting limits and the bounds on the mean row weight. |
| Proposition 2.3 | `analytic_upper_bound` | Finite approximation data suffice. A single remainder tending to zero applies to all nonvanishing choices of minor. |
| Lemma 3.1 | `row_decomposition_dvd_det` | Divisibility in an arbitrary commutative ring. |
| Lemma 3.2 | `selectedMinor_row_decomposition` | Integer row coefficients and Gaussian-integer vectors for the actual selected minor. |
| Proposition 3.3 | `selectedMinor_normalized_lower_exact` | The cap hypothesis is imposed at the chosen height. The Taylor denominator uses the lcm up to Tᵢ−1. The constant is 4 log 2 and the error is (4 log 2) Fm/v₀ + 1/w∗. |
| Lemma 4.1 | `exists_rational_parameters_with_gap` | All five parameters can be chosen rational with the stated strict inequalities. The audit also checks the two limiting ratios used in the proof of Theorem 1.1. |
| Lemma 5.1 | `smooth_covering` | Divisibility and both size bounds for the covering power. |

The proof of Theorem 1.1 specializes the interpolation construction to its actual centers and may weaken the sharp arithmetic estimate when allocating its error budget. The manifest also audits Theorem 2.1 and Proposition 3.3 in the forms stated in the paper. The verification covers the mathematical statements and their dependencies. Historical attributions and novelty are matters for bibliographic and expert review.
