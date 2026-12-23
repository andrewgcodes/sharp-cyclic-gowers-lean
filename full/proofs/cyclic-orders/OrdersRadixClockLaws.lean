import OrdersRadixClockModel

/-! The clock keeps integer polynomial multiplication and the
signed axis rule. Only the first layer can acquire a new letter. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Nil.Transfer (circle circle_heights)
open ArrayLift (Layer IntegerLaw SignedAxes IntForm)
variable {ι : Type} [Fintype ι] {d : ι → ℕ} {k N : ℕ}
variable (G : ∀ i, Model (d i)) (hk : 1 ≤ k)


theorem clock_integer (hi : ∀ i, IntegerLaw (G i)) : IntegerLaw (clockModel G hk) := by
  apply Shear.interleaved_integer (clockFactors G hk)
  intro i
  cases i with
  | none => exact fun j => (IntForm.left j).add (IntForm.right j)
  | some i => exact hi i

theorem clock_signed (hs : ∀ i, SignedAxes (G i)) : SignedAxes (clockModel G hk) := by
  apply Shear.interleaved_signed (clockFactors G hk)
  intro i
  cases i with
  | none =>
    let T := circle (k+1) (Nat.succ_le_succ hk)
    have he (x y : Vec 1) : T.comm x y = 0 := by
      rw [Model.comm,show T.mul x y = T.mul y x from add_comm _ _,T.mul_inv]
    exact fun _ _ => Or.inl (fun _ _ => he _ _)
  | some i => exact hs i

lemma circle_layer (h : ℕ) :
    Fintype.card (Layer (circle (k+1) (Nat.succ_le_succ hk)).w h) ≤
      if h ≤ 1 then 1 else 0 := by
  split
  · exact (Fintype.card_le_of_injective (fun a => a.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin 1)
  next h' =>
    apply le_of_eq
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun a => h' a.property⟩

theorem clock_layers (h : ℕ) :
    Fintype.card (Layer (clockModel G hk).w h) ≤
      (if h ≤ 1 then 1 else 0) + ∑ i, Fintype.card (Layer (G i).w h) := by
  refine (Shear.interleaved_layers (clockFactors G hk) h).trans ?_
  rw [Fintype.sum_option]
  exact Nat.add_le_add (circle_layer hk h) le_rfl

#print axioms clock_integer
#print axioms clock_signed
#print axioms circle_layer
#print axioms clock_layers

end Cyclic.Orders.Joint.Radix
end
