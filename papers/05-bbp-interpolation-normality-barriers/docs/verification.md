# Verification and Formalization

This repository separates the formal Lean 4.36.0 proof artifact from the standalone mathematical exposition while maintaining automated cross-checks for both.

## Recorded Release Integrity Checks

Without installing Lean, anyone can verify that all recorded hashes, replay summaries, axiom logs, paper exports, and links match:

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

Expect `check_release.py` to report `Checked 7 source hashes, 7 module replays, and 74 declaration records`.

## Full Lean 4.36.0 Rebuild and Kernel Replay

To rebuild all 7 Lean modules cold (`initial_cached == 0`) against pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [verification/manifest.json](../verification/manifest.json)) using Lean `v4.36.0` ([lean-toolchain](../lean-toolchain)):

```sh
python3 scripts/verify.py --mathlib /path/to/pinned/mathlib --out /tmp/p3_cold --jobs 3 --replay
```

## Axiom Audit and Paper-to-Lean Map

All 74 public `#print axioms` declarations in [lean/Main.lean](../lean/Main.lean) (spanning 7,673 lines across 7 cold-built modules under namespace `BBPBarriers`) depend exclusively on `[propext, Classical.choice, Quot.sound]` ([verification/axioms.log](../verification/axioms.log)):

- **Module 1 (`EulerBetaReciprocity.lean`, 20 endpoints — Lemmas 2.1–2.2, Theorem 1.1, and Lemmas 3.1–3.4):** `eulerBetaTerm_eq_doubleFact`, `eulerBetaTerm_den_odd`, `eulerBetaTerm_den_prime_le`, `eulerBetaTerm_eq_integral`, `pi_sub_eulerBetaSum_eq_integral`, `eulerBeta_tail_bounds`, `hasSum_eulerBetaTerm`, `eulerBetaTerm_pInt_flat`, `p_mul_eulerBetaTerm_pole`, `p_mul_eulerBetaTerm_active`, `p_mul_eulerBetaBlock_complete`, `eulerBeta_crt_reciprocity_flat`, `eulerBeta_crt_reciprocity_active`, `eulerBeta_crt_first_plateau`, `crt_unit_lift_exists`, `cross_base_band_disjoint_2_3`, `eulerBeta_plateau_bands_disjoint`, `bourgain_chang_block_split`, `gram_conditional_cancellation`, `gram_partition_conditional_cancellation` (note that `bourgain_chang_block_split` takes the blockwise bound as a hypothesis and the two band-disjointness lemmas verify endpoint inequalities; the Prime Number Theorem count and Bourgain--Chang Corollary 4.5 step concluding Theorem 1.2 are proved on paper)
- **Module 2 (`BBPFormula.lean`, 12 endpoints — Proposition 4.1):** `bbpTerm_eq_poly`, `bbpTerm_bounds`, `bbpTerm_den_odd`, `bbpTerm_resultant_coprime`, `bbpTerm_div_pow_eq_integral`, `pi_eq_bbp_integral`, `bbp_partial_sum_error`, `hasSum_bbp`, `bbpHead_den_odd`, `bbpHead_add_bbpTail`, `bbpTail_bounds`, `bbpOrbit_eq_fract_shift` (the $4$-pole Baker linear-independence remark is proved on paper)
- **Module 3 (`BBPZeroRelation.lean`, 10 endpoints — Propositions 4.2–4.3 and algebraic/residue core of Theorem 1.3(1)):** `chi8Mod8_eq_chi8`, `bbpEvenTerm_add_bbpOddTerm`, `bbpHead_eq_even_add_odd`, `bbpZeroStep_eq_poly`, `bbpZeroRel_den_odd`, `bbpEvenTerm_bounds`, `tendsto_bbpEvenHead_div_pow_zero`, `bbpZeroRel_bounds`, `bbpZeroRel_top_band_residue`, `bbpZeroRel_crt_numerator_coprime` (the Bailey Formula (111) shift identity $Z_n = G_n - 1/(8n+7)$ and the Bourgain--Chang deletion conclusion of Theorem 1.3(1) are proved on paper)
- **Module 4 (`AllBandAndDisk.lean`, 6 endpoints — Proposition 5.1, irrationality wall of Theorem 1.3(3), and Proposition 5.2(1)):** `eulerBetaZeroDiff_bounds`, `eulerBetaZeroDiff_same_pPrimary`, `eulerBetaZeroDiff_plateau_residue`, `allBandZeroHead_spec`, `allPrime_zeroHead_contradicts_irrational`, `diskCount_mod_eight` (`allBandZeroHead_spec` proves the error bound, prime matching, and denominator containment; the PNT band nonemptiness in Theorem 1.3(2) and the $x \in \mathbb{Z}[1/b]$ characterization in Theorem 1.3(3) are proved on paper)
- **Module 5 (`PotentialGame.lean`, 9 endpoints — Lemmas 6.1–6.3 and Theorem 6.4):** `potentialWinningOn_iInter`, `potentialWinning_iInter`, `potentialWinning_iInter_countable`, `openBall_hits_cells_card_le`, `dyadic_pruning_step`, `dyadic_cantor_tree`, `dyadic_tree_dimH_ge`, `potentialWinningOn_dimH_Icc_ge`, `potentialWinning_dimH_Icc_eq_one` (`dyadic_tree_dimH_ge` proves the Hausdorff-dimension lower bound for the image of the dyadic coding)
- **Module 6 (`BarrierAllBase.lean`, 17 endpoints — Lemmas 7.1–7.4 and dimension/membership assertions of Theorem 1.4(1)–(2)):** `potentialWinning_compl_countable`, `potentialWinning_transcendental`, `potentialWinning_irrational`, `potentialWinning_badlyApprox`, `ridout_reduced_separation`, `ridout_of_reduced_and_irrational`, `potentialWinning_ridoutReduced`, `potentialWinning_ridout`, `nonDenseWordSet_omits_word`, `potentialWinningOn_nonDenseWordSet`, `potentialWinning_nonDenseBase`, `allBaseBarrier_potentialWinning`, `allBaseBarrier_dimH_eq_one`, `allBaseBarrier_mem_props`, `uniform_allBase_wordLength_budget`, `allBaseUniformBarrier_dimH_ge`, `allBaseUniformBarrier_omits_all_words` (`allBaseBarrier_mem_props` proves transcendence, $\operatorname{Bad}$, Ridout, and $\mathrm{ND}_b$ membership, from which $\mu(x) = 2$ and $\mu_b(x) = 1$ follow on paper)

## Explicit External Input and Paper-Only Companions

The composite exponential-sum estimate of Bourgain and Chang (2006, Corollary 4.5) and Prime Number Theorem prime-band counts powering Theorem 1.2 and the one-prime-deleted cancellation conclusion of Theorem 1.3(1) are applied on paper. The $4$-pole Baker linear-independence remark in §4.1, the Bailey Formula (111) finite shift comparison in Proposition 4.2, the $x \in \mathbb{Z}[1/b]$ equivalence in Theorem 1.3(3), the companion analytic barriers of Proposition 5.2(2)–(3) (negative integer-radius mean drift $-c_\square$, scaled-disk countermodel, and Dirichlet-hyperbola denominator), Proposition 5.3 (AGM $2$-adic tower degree, Weil height upper bound, and continuous deformation onto $[3, 4]$), Proposition 5.4 (hypertranscendence of $F_{\mathrm{PF}}(z)$), the $\mu(x) = 2$ and $\mu_b(x) = 1$ deductions in Theorem 1.4(1), and the Mahler $S$-number refinement of Proposition 7.5 and Theorem 1.4(3) are proved directly on paper in [paper/main.tex](../paper/main.tex).
