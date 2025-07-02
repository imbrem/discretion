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
  "https://github.com/leanprover-community/mathlib4.git" @ "8386af85095c985aa33ed448aa9890a40cc5fa00"

@[default_target]
lean_lib «Discretion» where
  -- add any library configuration options here
