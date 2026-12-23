import OrdersShearLayerSum

/-! The top coordinate is the constant monomial from
the cubic factor. The quadratic factor contributes none,
including when either of the input tuples is empty. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}


lemma top_upper (r s : ℕ) : Fintype.card (Layer (combined r s).w 3) ≤ 1 := by
  have hl := last_card r (by decide : 2 ≤ 3)
  have hr := high_card 2 s (by decide : 2 ≤ 3)
  rw [faces_above (by decide : 2 < 3)] at hr
  exact (combined_card r s 3).trans (by omega)

lemma top_nonempty (r s : ℕ) : Nonempty (Layer (combined r s).w 3) := by
  have hb : blanks (origin 3 r) = 3 := by simp [blanks,origin]
  let a : Faces 3 r 1 := ⟨origin 3 r,by omega⟩
  let j := key (k:=3) (r:=r) (.inr a)
  refine ⟨⟨Nil.Interleaved.key (factors r s) false j,?_⟩⟩
  have hj : 3 ≤ grade 3 r j := by
    unfold j
    rw [grade_key]
    exact hb.ge
  exact hj.trans_eq (Nil.Interleaved.weight_key (factors r s) false j).symm

theorem top_card (r s : ℕ) : Fintype.card (Layer (combined r s).w 3) = 1 :=
  le_antisymm (top_upper r s) (Fintype.card_pos_iff.mpr (top_nonempty r s))

#print axioms top_upper
#print axioms top_nonempty
#print axioms top_card

end Cyclic.Orders.Joint.Shear
end
