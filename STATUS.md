# Current-Mathlib premonoidal kernel status

## Scope

This branch isolates the smallest genuinely premonoidal layer from the legacy
library. It deliberately depends on `MonoidalCategoryStruct`, not Mathlib's
`MonoidalCategory`: left and right whiskering are independent, and exchange is
available only from an explicit `Central` instance.

## Exact pins

- Lean: `leanprover/lean4:v4.34.0-rc2`
- Mathlib: `e310d11de5a2c247a686a9d054fb8526cdd30e06`

## Last green checkpoint

The branch is green before commit with:

```sh
lake update
lake exe cache get
lake build PremonoidalKernel
```

The focused target builds the kernel and regression examples only. The legacy
`Discretion` target is intentionally outside this checkpoint.

## Current Mathlib migration decisions

- Morphism tensor notation changed from the legacy overloaded `f ⊗ g` to
  `f ⊗ₘ g`; object tensor remains `X ⊗ Y`.
- Mathlib still exposes `MonoidalCategoryStruct` with separate `whiskerLeft`
  and `whiskerRight`, so it remains a suitable carrier for a genuinely
  premonoidal hierarchy.
- Mathlib now defines its own `MonoidalCategory.Pentagon`; the custom predicate
  is qualified as `PremonoidalCategory.Pentagon` to avoid ambiguity.
- No Mathlib global exchange theorem is imported into the custom hierarchy.
  The regression signatures require `[Central f]` or `[Central g]` exactly
  where the whiskering order is exchanged.

## Representative axiom audit

`lake build PremonoidalKernel` reports:

```text
'CategoryTheory.PremonoidalCategory.tensorHom_eq_ltimes' does not depend on any axioms
'CategoryTheory.PremonoidalCategory.tensorHom_eq_rtimes_of_left' does not depend on any axioms
'CategoryTheory.PremonoidalCategory.tensorHom_eq_rtimes_of_right' does not depend on any axioms
```

There are no `sorry`, `admit`, or project axioms in the kernel or tests.

## Deliberately deferred

- Compatibility layers for downstream legacy notation and theorem names.
- Centrality of inverse coherence maps and the full derived lemma surface.
- Coherence tactics, braided structure, effectful categories, and all other
  downstream modules.
- A build of the full legacy `Discretion` target.
