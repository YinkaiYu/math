import Lake
open Lake DSL

package bbpNormalityBarriers where
  srcDir := "lean"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib BBPBarriers where
  roots := #[`Main]
  globs := #[.one `Main,
    .one `EulerBetaReciprocity,
    .one `BBPFormula,
    .one `BBPZeroRelation,
    .one `AllBandAndDisk,
    .one `PotentialGame,
    .one `BarrierAllBase]
