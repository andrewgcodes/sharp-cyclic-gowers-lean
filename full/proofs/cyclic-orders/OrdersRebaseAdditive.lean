import OrdersRebaseAugment

/-! The centered tuple is additive modulo integers
whenever the input has an affine clock expression modulo
the lattice. The class calculation uses exact integer rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {H : Type} [AddCommGroup H] {Z : H → Vec b} {F ψ : H → Vec r}


lemma add_integer (hx : integral x) (hy : integral y) : integral (x+y) := by
  simpa only [zero_sub,sub_neg_eq_add] using hx.sub (Nil.integral_zero.sub hy)

lemma congruent_lift (hψ : AffineLift ψ) (h : ∀ z, integral (ψ z - F z)) :
    AffineLift F := by
  intro i j
  have hh := (hψ i j).sub ((add_integer (h i) (h j)).sub (h (i+j)))
  convert hh using 1
  abel

lemma integral_composition (R : Fin r → Vec b) (hz : AffineLift Z) :
    AffineLift (fun z => whole R (Z z)) := by
  intro i j
  have h := whole_integer R (hz i j)
  rwa [map_sub,map_add] at h

theorem adjusted_affine (hψ : AffineLift ψ) (hz : AffineLift (fun z => Z z - c))
    (h : ∀ z, integral (a + ψ z + rows R (Z z) - F z)) :
    AffineLift (fun z => adjusted R a c (F z) (Z z)) := by
  apply congruent_lift (ψ:=fun z => ψ z + whole R (Z z - c)) _ (fun z => adjusted_class (h z))
  intro i j
  have he := add_integer (hψ i j) (integral_composition R hz i j)
  have regroup (x y z u v w : Vec r) :
      x + u + (y + v) - (z + w) = (x + y - z) + (u + v - w) := by abel
  rw [regroup]
  exact he

theorem augmented_affine (hψ : AffineLift ψ) (hz : AffineLift (fun z => Z z - c))
    (h : ∀ z, integral (a + ψ z + rows R (Z z) - F z)) :
    AffineLift (fun z => augment R a c (F z) (Z z)) := by
  have h₁ : AffineLift (fun _ : H => fun _ : Fin 1 => (1:ℝ)) := by
    intro i j l
    exact ⟨1,by simp⟩
  exact (adjusted_affine hψ hz h).append (hz.append h₁)

#print axioms add_integer
#print axioms congruent_lift
#print axioms integral_composition
#print axioms adjusted_affine
#print axioms augmented_affine

end Cyclic.Orders.Joint.Rebase
end
