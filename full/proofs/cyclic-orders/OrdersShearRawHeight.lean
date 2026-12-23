import OrdersShearRaw

/-! Transport the elementary commutator computation
back through the sorting equivalence. The inverse factors
occur in the order determined by the reversed product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)


lemma atom_neg (a : Slot k r) (s : ℝ) : atom a (-s) = (atom a s)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [atom_add,neg_add_cancel,atom_zero]

lemma unpack_axis (i : Fin (dim k r)) (s : ℝ) :
    (pack k r).symm (axis i s) = atom (order k r i) s := by
  rw [atom,key,Equiv.symm_apply_apply]

theorem unpack_comm (i j : Fin (dim k r)) (s t : ℝ) :
    (pack k r).symm ((raw k r).commAxis i j s t) =
      bracket (order k r i) (order k r j) s t := by
  change (pack k r).symm (join k r (join k r (axis i s) (axis j t))
    (join k r (axis i (-s)) (axis j (-t)))) = _
  simp only [unpack_join,unpack_axis,atom_neg,bracket,mul_inv_rev]

theorem unit_comm (k r : ℕ) : (raw k r).UnitComm := by
  intro i j
  rcases bracket_cases (order k r i) (order k r j) with hz|⟨c,hp⟩|⟨c,hn⟩
  · left
    intro s t
    apply (pack k r).symm.injective
    rw [unpack_comm,hz,unpack_zero]
  · refine Or.inr (Or.inl ⟨key c,?_⟩)
    intro s t
    apply (pack k r).symm.injective
    rw [unpack_comm,hp,atom]
  refine Or.inr (Or.inr ⟨key c,?_⟩)
  intro s t
  apply (pack k r).symm.injective
  rw [unpack_comm,hn,atom]

#print axioms atom_neg
#print axioms unpack_axis
#print axioms unpack_comm
#print axioms unit_comm

end Cyclic.Orders.Joint.Shear
end
