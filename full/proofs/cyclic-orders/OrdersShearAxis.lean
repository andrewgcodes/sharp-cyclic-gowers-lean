import OrdersShearTransport

/-! Read a sorted coordinate axis as one elementary
translation or one monomial shear. The statement for
shears includes the omitted full coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)


def atom (a : Slot k r) (t : ℝ) :=
  (pack k r).symm (axis (key a) t)

def travel (a : Fin k × Fin r) (t : ℝ) : Shifts k r :=
  fun j i => if (j,i) = a then t else 0

def term (a : Address k r) (t : ℝ) : Coefficients k r :=
  fun b => if b = a then t else 0

lemma read_atom (a b : Slot k r) (t : ℝ) :
    read (atom a t) b = if b = a then t else 0 := by
  rw [atom,unpack_key]
  simp only [axis,key,Equiv.apply_eq_iff_eq]

lemma travel_base (a : Fin k × Fin r) (t : ℝ) :
    (atom (.inl a) t).base = travel a t := by
  funext j i
  change read (atom (.inl a) t) (.inl (j,i)) = _
  rw [read_atom]
  simp only [Sum.inl.injEq,travel]

lemma travel_poly (a : Fin k × Fin r) (t : ℝ) :
    (atom (.inl a) t).poly = 0 := by
  refine Proper.ext (atom (.inl a) t).valid (fun _ _ => rfl) ?_
  intro b
  change read (atom (.inl a) t) (.inr b) = 0
  simp [read_atom]

lemma term_base (a : Faces k r 1) (t : ℝ) :
    (atom (.inr a) t).base = 0 := by
  funext j i
  change read (atom (.inr a) t) (.inl (j,i)) = 0
  simp [read_atom]

lemma term_poly (a : Faces k r 1) (t : ℝ) :
    (atom (.inr a) t).poly = term a.val t := by
  have hp : Proper (term a.val t) := by
    intro b hb
    have he : b ≠ a.val := by
      intro hh
      rw [hh] at hb
      have := a.property
      omega
    exact if_neg he
  refine Proper.ext (atom (.inr a) t).valid hp ?_
  intro b
  change read (atom (.inr a) t) (.inr b) = _
  rw [read_atom]
  by_cases h : b = a
  · subst b
    simp [term]
  have hn : b.val ≠ a.val := fun he => h (Subtype.ext he)
  simp [term,h,hn]

#print axioms read_atom
#print axioms travel_base
#print axioms travel_poly
#print axioms term_base
#print axioms term_poly

end Cyclic.Orders.Joint.Shear
end
