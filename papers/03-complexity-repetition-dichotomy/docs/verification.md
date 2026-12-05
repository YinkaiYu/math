# Verification and Formalization

This repository separates the formal Lean 4.36.0 proof artifact from the standalone mathematical exposition while maintaining automated cross-checks for both.

## Recorded Release Integrity Checks

Without installing Lean, anyone can verify that all recorded hashes, replay summaries, axiom logs, paper exports, and links match:

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

Expect `check_release.py` to report `Checked 10 source hashes, 10 module replays, and 49 declaration records`.

## Full Lean 4.36.0 Rebuild and Kernel Replay

To rebuild all 10 Lean modules cold (`initial_cached == 0`) against pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [verification/manifest.json](../verification/manifest.json)) using Lean `v4.36.0` ([lean-toolchain](../lean-toolchain)):

```sh
python3 scripts/verify.py --mathlib /path/to/pinned/mathlib --out /tmp/p1_cold --jobs 3 --replay
```

## Axiom Audit and Paper-to-Lean Map

All 49 public `#print axioms` declarations in [lean/Main.lean](../lean/Main.lean) depend exclusively on `[propext, Classical.choice, Quot.sound]` ([verification/axioms.log](../verification/axioms.log)):

- **Section 2 (Separation & Rauzy Surplus-2 Mechanism):** `firstRepeat_le_complexity`, `separated_of_criticalExponentLeTwo`, `separated_of_smoothPartBound`, `match_binDiff_iff`, `signedSeparated_of_smoothPartBound`, `separated_binDiff_of_signedSeparated`, `aperiodic_binDiff`, `reduced_multigraph_hasGapWitness`, `complexity_three_window_match`, `local_exponent_of_low_complexity`
- **Theorem 1.1 (Complexity Threshold Three):** `liminf_complexity_ge_three`, `aperiodic_digit`, `liminf_complexity_ge_three_digit`, `liminf_complexity_ge_three_binDiff`
- **Theorem 1.2 (Binary Sharpness):** `tm_no_cube`, `tm_no_overlap`, `tm_criticalExponentLeTwo`, `tm_aperiodic`, `complexity_tm_two_pow_add_one`, `sharpWord_aperiodic`, `sharpWord_match_bound`, `sharpWord_separated`, `sharpWord_comp_match_lt`, `sharpWord_signedSeparated`, `sharpWord_complexity_upper`
- **Theorem 1.3(1)–(2) (Rote & Episturmian):** `uniform_rote_hamming` (audits $(A, k_0) = (0, 1)$; fixed $(A, k_0)$ is proved directly in §4.2), `epiFactor_squarefree_length_le`, `episturmian_window_overlap`, `uniform_episturmian_hamming`, `uniform_episturmian_hamming_of_smoothPartBound` (fixed $D$)
- **Theorem 1.3(3) & Section 5 (Pad\'e & Substitutions):** `block_ridout_bound`, `constant_digit_sum_bound`, `pade_bound`, `certF_no_block_match`, `complete_243_uniform_hamming`, `threeUniform_6557_exclusion` (fixed-point i.o. disagreement), `threeUniform_all_bijective_exclusion`, `leech_uniform_hamming`, `ptm_ge_uniform_hamming` (fixed $k \ge D$), `ptm_2_3_uniform_hamming`, `baumSweet_hamming` (fixed word and fixed $\tau$, upgraded by finite maximum to $\tau$-uniform), `chacon_hamming`, `tribonacci_hamming`
- **Theorem 1.4 (Rudin--Shapiro Rank Obstruction):** `rs_eq_neg_one_pow_count11`, `rs_half_block_product`, `rs_matrix_injective`, `rs_block_matrix_injective`
- **Proposition 1.5 (Hall + 2-adic Ruler):** `complexity_hall_upper`, `nr_complexity_quadratic` (audits complexity inequalities $\lfloor k/250 \rfloor^2 \le p_z(k) \le 100k^2$ for $k \ge 900$; squarefreeness of $y$ and separation of $z$ are proved directly in §3.2)
