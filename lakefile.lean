import Lake
open Lake DSL

package PlonkyCatLean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib PlonkyCatLean where
  srcDir := "."

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "c290b55c6ec09dd4a2afce6d695b90c6d8ec16fb"

require «kan-tactics» from ".." / "kan-tactics"
