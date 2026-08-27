import Lake
open Lake DSL

package «discretion» where
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`pp.proofs.withType, false⟩
  ]
  -- add any additional package configuration options here

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "e310d11de5a2c247a686a9d054fb8526cdd30e06"

@[default_target]
lean_lib «Discretion» where
  -- add any library configuration options here

lean_lib «PremonoidalKernel» where
  roots := #[`PremonoidalKernel, `PremonoidalKernelTests]
