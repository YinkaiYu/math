import Lake
open Lake DSL

package piPower where
  srcDir := "lean"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib PiPower where
  roots := #[`Main, `ResearchDigitChanges, `ResearchPaperAnalysis, `ResearchPaperInterpolation,
    `ResearchPiConvergents, `ResearchPiOrbitLog, `ResearchTaylorDenominator,
    `OAI, `ResearchCheapTags, `ResearchClearedMinor, `ResearchClearedRows,
    `ResearchDeterminant, `ResearchRestrictedAnalysis, `ResearchRestrictedArithmetic,
    `ResearchRestrictedComparison, `ResearchRestrictedConclusion, `ResearchRestrictedExponent,
    `ResearchRestrictedParameters, `ResearchScaledOrbit, `ResearchSmoothDenominators]
  globs := #[.one `Main, .one `ResearchDigitChanges, .one `ResearchPaperAnalysis,
    .one `ResearchPaperInterpolation, .one `ResearchPiConvergents, .one `ResearchPiOrbitLog,
    .one `ResearchTaylorDenominator, .submodules `OAI, .one `ResearchCheapTags,
    .one `ResearchClearedMinor, .one `ResearchClearedRows, .one `ResearchDeterminant,
    .one `ResearchRestrictedAnalysis, .one `ResearchRestrictedArithmetic,
    .one `ResearchRestrictedComparison, .one `ResearchRestrictedConclusion,
    .one `ResearchRestrictedExponent, .one `ResearchRestrictedParameters,
    .one `ResearchScaledOrbit, .one `ResearchSmoothDenominators]
