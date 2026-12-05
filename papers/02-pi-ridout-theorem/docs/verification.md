# Verification and Formalization

This repository separates the formal Lean 4.36.0 proof artifact from the standalone mathematical exposition while maintaining strict cross-checking scripts between both.

## Recorded Release Integrity Checks

Without installing Lean, anyone can verify that all recorded hashes, replay summaries, axiom logs, paper exports, and the finite fifteen-block enumeration match:

```sh
python3 scripts/check_release.py
python3 research/verify_block_certificate.py
python3 scripts/export_paper.py --check
```

Expect `check_release.py` to report `Checked 927 source hashes, 64 module replays, and 37 declaration records`, and `verify_block_certificate.py` to report `All 32768 length-15 strings are covered`.

## Full Lean 4.36.0 Rebuild and Kernel Replay

To rebuild all 927 Lean modules from source and replay the 64 follow-up modules against pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [verification/manifest.json](../verification/manifest.json)) using Lean `v4.36.0` ([lean-toolchain](../lean-toolchain)):

```sh
lake exe cache get
lake build
python3 scripts/verify.py --mathlib .lake/packages/mathlib/.lake/build/lib/lean --replay
```

## Axiom Audit and Paper-to-Lean Map

All 37 public `#print axioms` declarations in [lean/Main.lean](../lean/Main.lean) depend exclusively on `[propext, Classical.choice, Quot.sound]` ([verification/axioms.log](../verification/axioms.log)):

- **Theorem 1.1 (Two-sided Ridout inequality):** `pi_prime_parts_expanded`, `PiNormality.Ridout.pi_two_sided_ridout`, `PiNormality.Ridout.pi_two_sided_reduced`, `PiNormality.Ridout.pi_one_sided_ridout`, `PiNormality.Ridout.pi_large_smooth_part`
- **Core analytic and arithmetic engine (Sections 2–4):** `PiNormality.MixedComparison.cofinal_full_rank`, `PiNormality.Ridout.normalized_bilateral_minor`
- **Corollary 1.2 (Continued-fraction convergents):** `PiNormality.Ridout.pi_convergent_subpower`, `PiNormality.Ridout.pi_convergent_prime_log_ratio`
- **Theorem 1.3 & Kmošek–Shallit sharpness:** `PiBlocks.pi_initial_two`, `PiBlocks.pi_complexity_two`, `PiBlocks.digit_eq_mathlib`, `PiBlocks.pi_variable_period`, `PiBlocks.sparse_power_complexity`, `PiBlocks.Kempner.*`
- **Theorem 1.4 & Corollary 1.5 (15-block & substitutions):** `PiBlocks.fifteen_certificate`, `PiBlocks.pi_fifteen`, `PiBlocks.pi_template_window`, `PiBlocks.pi_uniform_hamming`, `PiBlocks.pi_uniform_substitution_hamming`
- **Theorem 1.6 (Barrier measure & non-normality):** `PiOrbitConstruction.exists_joint_outside_countable`, `PiOrbitConstruction.ae_joint`, `PiOrbitConstruction.ae_mission_extreme_digits`, `PiOrbitConstruction.ae_mission_all_weak_limits`, `PiOrbitPacking.ae_all`, `PiOrbitDynamics.*`
