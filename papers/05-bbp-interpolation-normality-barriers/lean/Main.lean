/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Umbrella module `Main.lean`: imports all six formalization modules and prints axiom audits
for every primary theorem endpoint.
-/
import EulerBetaReciprocity
import BBPFormula
import BBPZeroRelation
import AllBandAndDisk
import PotentialGame
import BarrierAllBase

/-! ### Module 1: `EulerBetaReciprocity` -/
#print axioms BBPBarriers.eulerBetaTerm_eq_doubleFact
#print axioms BBPBarriers.eulerBetaTerm_den_odd
#print axioms BBPBarriers.eulerBetaTerm_den_prime_le
#print axioms BBPBarriers.eulerBetaTerm_eq_integral
#print axioms BBPBarriers.pi_sub_eulerBetaSum_eq_integral
#print axioms BBPBarriers.eulerBeta_tail_bounds
#print axioms BBPBarriers.hasSum_eulerBetaTerm
#print axioms BBPBarriers.eulerBetaTerm_pInt_flat
#print axioms BBPBarriers.p_mul_eulerBetaTerm_pole
#print axioms BBPBarriers.p_mul_eulerBetaTerm_active
#print axioms BBPBarriers.p_mul_eulerBetaBlock_complete
#print axioms BBPBarriers.eulerBeta_crt_reciprocity_flat
#print axioms BBPBarriers.eulerBeta_crt_reciprocity_active
#print axioms BBPBarriers.eulerBeta_crt_first_plateau
#print axioms BBPBarriers.crt_unit_lift_exists
#print axioms BBPBarriers.cross_base_band_disjoint_2_3
#print axioms BBPBarriers.eulerBeta_plateau_bands_disjoint
#print axioms BBPBarriers.bourgain_chang_block_split
#print axioms BBPBarriers.gram_conditional_cancellation
#print axioms BBPBarriers.gram_partition_conditional_cancellation

/-! ### Module 2: `BBPFormula` -/
#print axioms BBPBarriers.bbpTerm_eq_poly
#print axioms BBPBarriers.bbpTerm_bounds
#print axioms BBPBarriers.bbpTerm_den_odd
#print axioms BBPBarriers.bbpTerm_resultant_coprime
#print axioms BBPBarriers.bbpTerm_div_pow_eq_integral
#print axioms BBPBarriers.pi_eq_bbp_integral
#print axioms BBPBarriers.bbp_partial_sum_error
#print axioms BBPBarriers.hasSum_bbp
#print axioms BBPBarriers.bbpHead_den_odd
#print axioms BBPBarriers.bbpHead_add_bbpTail
#print axioms BBPBarriers.bbpTail_bounds
#print axioms BBPBarriers.bbpOrbit_eq_fract_shift

/-! ### Module 3: `BBPZeroRelation` -/
#print axioms BBPBarriers.chi8Mod8_eq_chi8
#print axioms BBPBarriers.bbpEvenTerm_add_bbpOddTerm
#print axioms BBPBarriers.bbpHead_eq_even_add_odd
#print axioms BBPBarriers.bbpZeroStep_eq_poly
#print axioms BBPBarriers.bbpZeroRel_den_odd
#print axioms BBPBarriers.bbpEvenTerm_bounds
#print axioms BBPBarriers.tendsto_bbpEvenHead_div_pow_zero
#print axioms BBPBarriers.bbpZeroRel_bounds
#print axioms BBPBarriers.bbpZeroRel_top_band_residue
#print axioms BBPBarriers.bbpZeroRel_crt_numerator_coprime

/-! ### Module 4: `AllBandAndDisk` -/
#print axioms BBPBarriers.eulerBetaZeroDiff_bounds
#print axioms BBPBarriers.eulerBetaZeroDiff_same_pPrimary
#print axioms BBPBarriers.eulerBetaZeroDiff_plateau_residue
#print axioms BBPBarriers.allBandZeroHead_spec
#print axioms BBPBarriers.allPrime_zeroHead_contradicts_irrational
#print axioms BBPBarriers.diskCount_mod_eight

/-! ### Module 5: `PotentialGame` -/
#print axioms BBPBarriers.potentialWinningOn_iInter
#print axioms BBPBarriers.potentialWinning_iInter
#print axioms BBPBarriers.potentialWinning_iInter_countable
#print axioms BBPBarriers.openBall_hits_cells_card_le
#print axioms BBPBarriers.dyadic_pruning_step
#print axioms BBPBarriers.dyadic_cantor_tree
#print axioms BBPBarriers.dyadic_tree_dimH_ge
#print axioms BBPBarriers.potentialWinningOn_dimH_Icc_ge
#print axioms BBPBarriers.potentialWinning_dimH_Icc_eq_one

/-! ### Module 6: `BarrierAllBase` -/
#print axioms BBPBarriers.potentialWinning_compl_countable
#print axioms BBPBarriers.potentialWinning_transcendental
#print axioms BBPBarriers.potentialWinning_irrational
#print axioms BBPBarriers.potentialWinning_badlyApprox
#print axioms BBPBarriers.ridout_reduced_separation
#print axioms BBPBarriers.ridout_of_reduced_and_irrational
#print axioms BBPBarriers.potentialWinning_ridoutReduced
#print axioms BBPBarriers.potentialWinning_ridout
#print axioms BBPBarriers.nonDenseWordSet_omits_word
#print axioms BBPBarriers.potentialWinningOn_nonDenseWordSet
#print axioms BBPBarriers.potentialWinning_nonDenseBase
#print axioms BBPBarriers.allBaseBarrier_potentialWinning
#print axioms BBPBarriers.allBaseBarrier_dimH_eq_one
#print axioms BBPBarriers.allBaseBarrier_mem_props
#print axioms BBPBarriers.uniform_allBase_wordLength_budget
#print axioms BBPBarriers.allBaseUniformBarrier_dimH_ge
#print axioms BBPBarriers.allBaseUniformBarrier_omits_all_words
