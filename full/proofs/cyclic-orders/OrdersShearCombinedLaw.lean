import OrdersShearInterleavedLaw

/-! Only the factor of the first generator can have a
nonzero commutator. Its sign and single output coordinate
survive the global sorting of the product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model axis)
open ArrayLift (IntForm IntegerLaw SignedAxes)
variable {ι : Type} [Fintype ι] {d : ι → ℕ} (G : ∀ i, Model (d i))


theorem interleaved_signed (hs : ∀ i, SignedAxes (G i)) :
    SignedAxes (Nil.Interleaved.model G) := by
  refine Nil.Interleaved.all_keys G ?_
  intro i j b
  rcases Nil.Interleaved.comm_cases G i (Nil.Interleaved.key G i j) b with hz|⟨c,e,he⟩
  · left
    intro s t
    apply Nil.Interleaved.ext_read G
    intro u
    by_cases hu : u = i
    · subst u
      exact hz s t
    exact other_comm G hu j s _
  rcases hs i c e with h|⟨a,h⟩
  · left
    intro s t
    apply Nil.Interleaved.ext_read G
    intro u
    by_cases hu : u = i
    · subst u
      exact (he s t).trans (h s t)
    exact other_comm G hu j s _
  refine Or.inr ⟨Nil.Interleaved.key G i a,?_⟩
  have lift (s t v : ℝ) (hv : (G i).comm (axis c s) (axis e t) = axis a v) :
      (Nil.Interleaved.model G).comm (axis (Nil.Interleaved.key G i j) s) (axis b t) =
        axis (Nil.Interleaved.key G i a) v := by
    apply Nil.Interleaved.ext_read G
    intro u
    by_cases hu : u = i
    · subst u
      rw [he,hv,same_axis]
    rw [other_comm G hu,other_axis G hu]
  exact h.imp (fun h s t => lift _ _ _ (h s t)) (fun h s t => lift _ _ _ (h s t))

theorem combined_integer (r s : ℕ) : IntegerLaw (combined r s) := by
  apply interleaved_integer (factors r s)
  intro i
  cases i
  · exact integer_law 3 r
  exact integer_law 2 s

theorem combined_signed (r s : ℕ) : SignedAxes (combined r s) := by
  apply interleaved_signed (factors r s)
  intro i
  cases i
  · exact signed_axes 3 r
  exact signed_axes 2 s

#print axioms interleaved_signed
#print axioms combined_integer
#print axioms combined_signed

end Cyclic.Orders.Joint.Shear
end
