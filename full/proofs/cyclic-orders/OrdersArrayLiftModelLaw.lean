import OrdersArrayLiftCoeffForm

/-! The sorted coefficient model inherits the two hypotheses
needed for a further array construction. They hold on this same
model without replacing its lattice or its ordered coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {e : ℕ}


variable (G : Model d) (m : ℕ)

lemma component_form (P : Vec (dim G m) → Vec (dim G m) → Vec (dim G m))
    (hp : Shear.VectorForm P) (i : Fin d) :
    CoeffForm (fun x y => component G m (P x y) i) := by
  intro t
  by_cases ht : 1 + degree t ≤ G.w i
  · let a : Coeff G.w m 1 := ⟨(i,t),ht⟩
    have he (x y) : coeff t (component G m (P x y) i) = P x y (key G m a) :=
      lookup G m (P x y) a
    simp only [he]
    exact hp _
  have he (x y) : coeff t (component G m (P x y) i) = 0 :=
    outside G _ _ _ ht
  simp only [he]
  exact IntForm.zero

theorem join_form (hl : IntegerLaw G) : Shear.VectorForm (join G m) := by
  intro i
  obtain ⟨R,hr,he⟩ := (hl (letter G m i)).expand
    (P:=fun a x _ => component G m x a) (Q:=fun a _ y => component G m y a)
    (component_form G m (fun x _ => x) IntForm.left)
    (component_form G m (fun _ y => y) IntForm.right)
  have hh (x y) : component G m (join G m x y) (letter G m i) = R x y := by
    apply MvPolynomial.funext
    intro z
    simp only [component_eval,value_join,he]
  have h := hr (powers G m i)
  simp only [← hh,component_at] at h
  exact h

theorem lifted_integer (h : Closed G m) (hl : IntegerLaw G) :
    IntegerLaw (raw G m h).model :=
  Shear.ordered_integer (R:=raw G m h) (join_form G m hl)

theorem lifted_signed (h : Closed G m) (hs : SignedAxes G) :
    SignedAxes (raw G m h).model := by
  intro a b
  have ht := raw_unit G m h hs
  simp only [(raw G m h).commAxis_eq ht]
  rcases ht a b with hz|⟨c,hc⟩|⟨c,hc⟩
  · exact Or.inl hz
  · exact Or.inr ⟨c,Or.inl hc⟩
  exact Or.inr ⟨c,Or.inr hc⟩

#print axioms component_form
#print axioms join_form
#print axioms lifted_integer
#print axioms lifted_signed

end Cyclic.Orders.Joint.ArrayLift
end
