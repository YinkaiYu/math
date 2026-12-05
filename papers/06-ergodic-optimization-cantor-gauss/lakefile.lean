import Lake
open Lake DSL

package ergodicCantorGauss where
  srcDir := "lean"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib CantorGauss where
  roots := #[`Main]
  globs := #[.one `Main,
    .one `CoboundaryBandwidth,
    .one `GaussianOptimum,
    .one `TwoSaddleAndNorms,
    .one `AllBaseUniqueness]
