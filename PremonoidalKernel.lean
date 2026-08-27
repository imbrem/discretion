import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Minimal premonoidal kernel

This file deliberately assumes only `MonoidalCategoryStruct`, not Mathlib's
`MonoidalCategory`. Left and right whiskering are independently functorial;
interchange is available only through `Central` hypotheses.
-/

universe v u

namespace CategoryTheory

open Category
open MonoidalCategory

namespace PremonoidalCategory

export MonoidalCategoryStruct
  (tensorObj whiskerLeft whiskerRight tensorHom tensorUnit associator leftUnitor rightUnitor)

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct C]

/-- Left-to-right composite of independent whiskerings. -/
abbrev ltimes {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : X ⊗ X' ⟶ Y ⊗ Y' :=
  f ▷ X' ≫ Y ◁ g

/-- Right-to-left composite of independent whiskerings. -/
abbrev rtimes {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : X ⊗ X' ⟶ Y ⊗ Y' :=
  X ◁ g ≫ f ▷ Y'

scoped infixr:81 " ⋉ " => ltimes
scoped infixl:81 " ⋊ " => rtimes

/-- A central morphism exchanges with every morphism in both positions. -/
class Central {X Y : C} (f : X ⟶ Y) : Prop where
  left_exchange : ∀ {X' Y' : C} (g : X' ⟶ Y'), f ⋉ g = f ⋊ g
  right_exchange : ∀ {X' Y' : C} (g : X' ⟶ Y'), g ⋉ f = g ⋊ f

attribute [reassoc] Central.left_exchange Central.right_exchange

/-- The premonoidal pentagon equation, stated without global interchange. -/
def Pentagon (W X Y Z : C) : Prop :=
  (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
    (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom

end PremonoidalCategory

open PremonoidalCategory

/-- Premonoidal structure: separate whiskerings plus central coherence maps. -/
class PremonoidalCategory (C : Type u) [Category.{v} C] extends MonoidalCategoryStruct C where
  tensorHom_def {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g
  whiskerLeft_id : ∀ X Y : C, X ◁ 𝟙 Y = 𝟙 (X ⊗ Y)
  id_whiskerRight : ∀ X Y : C, 𝟙 X ▷ Y = 𝟙 (X ⊗ Y)
  whiskerLeft_comp : ∀ (W : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g
  comp_whiskerRight : ∀ {W X Y : C} (f : W ⟶ X) (g : X ⟶ Y) (Z : C),
    (f ≫ g) ▷ Z = f ▷ Z ≫ g ▷ Z
  associator_central : ∀ {X Y Z : C}, Central (α_ X Y Z).hom
  leftUnitor_central : ∀ {X : C}, Central (λ_ X).hom
  rightUnitor_central : ∀ {X : C}, Central (ρ_ X).hom
  associator_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom =
      (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  leftUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    𝟙_ C ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f
  rightUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    f ▷ 𝟙_ C ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f
  pentagon : ∀ W X Y Z : C, PremonoidalCategory.Pentagon W X Y Z
  triangle : ∀ X Y : C,
    (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y

attribute [reassoc] PremonoidalCategory.tensorHom_def
attribute [reassoc, simp] PremonoidalCategory.whiskerLeft_id
attribute [reassoc, simp] PremonoidalCategory.id_whiskerRight
attribute [reassoc, simp] PremonoidalCategory.whiskerLeft_comp
attribute [reassoc, simp] PremonoidalCategory.comp_whiskerRight

attribute [instance] PremonoidalCategory.associator_central
attribute [instance] PremonoidalCategory.leftUnitor_central
attribute [instance] PremonoidalCategory.rightUnitor_central

namespace PremonoidalCategory

variable {C : Type u} [Category.{v} C] [PremonoidalCategory C]

/-- Tensor morphisms use left-to-right whiskering by definition. -/
@[reassoc]
theorem tensorHom_eq_ltimes {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = f ⋉ g :=
  PremonoidalCategory.tensorHom_def f g

/-- A central left morphism permits the opposite whiskering order. -/
@[reassoc]
theorem tensorHom_eq_rtimes_of_left {X Y X' Y' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') [Central f] :
    f ⊗ₘ g = f ⋊ g :=
  (tensorHom_eq_ltimes f g).trans (Central.left_exchange g)

/-- A central right morphism permits the opposite whiskering order. -/
@[reassoc]
theorem tensorHom_eq_rtimes_of_right {X Y X' Y' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') [Central g] :
    f ⊗ₘ g = f ⋊ g :=
  (tensorHom_eq_ltimes f g).trans (Central.right_exchange f)

end PremonoidalCategory

end CategoryTheory
