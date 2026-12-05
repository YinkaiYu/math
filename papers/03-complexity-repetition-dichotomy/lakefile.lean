import Lake
open Lake DSL

package complexityThreshold where
  srcDir := "lean"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib ComplexityThreshold where
  roots := #[`Main]
  globs := #[.one `Main,
    .one `Separation,
    .one `RauzyCertData,
    .one `RauzySurplusTwo,
    .one `ComplexityThree,
    .one `BinarySharpness,
    .one `Episturmian,
    .one `Substitutions243,
    .one `RudinShapiroRank,
    .one `NicholsonRampersad]
