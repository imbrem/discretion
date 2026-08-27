import PremonoidalKernel

universe v u

namespace CategoryTheory.PremonoidalKernelTests

open CategoryTheory
open CategoryTheory.Category
open CategoryTheory.MonoidalCategory
open CategoryTheory.PremonoidalCategory

variable {C : Type u} [Category.{v} C] [PremonoidalCategory C]

example (X Y : C) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by simp

example (X Y : C) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by simp

example (W : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by simp

example {W X Y : C} (f : W ⟶ X) (g : X ⟶ Y) (Z : C) :
    (f ≫ g) ▷ Z = f ▷ Z ≫ g ▷ Z := by simp

example {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [Central f] :
    f ▷ X' ≫ Y ◁ g = X ◁ g ≫ f ▷ Y' :=
  Central.left_exchange g

example {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [Central g] :
    f ▷ X' ≫ Y ◁ g = X ◁ g ≫ f ▷ Y' :=
  Central.right_exchange f

example {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [Central f] :
    f ⊗ₘ g = X ◁ g ≫ f ▷ Y' :=
  tensorHom_eq_rtimes_of_left f g

example (W X Y Z : C) : PremonoidalCategory.Pentagon W X Y Z :=
  PremonoidalCategory.pentagon W X Y Z

example (X Y : C) :
    (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y :=
  PremonoidalCategory.triangle X Y

example (X Y Z : C) : Central (α_ X Y Z).hom := inferInstance
example (X : C) : Central (λ_ X).hom := inferInstance
example (X : C) : Central (ρ_ X).hom := inferInstance

#print axioms PremonoidalCategory.tensorHom_eq_ltimes
#print axioms PremonoidalCategory.tensorHom_eq_rtimes_of_left
#print axioms PremonoidalCategory.tensorHom_eq_rtimes_of_right

end CategoryTheory.PremonoidalKernelTests
