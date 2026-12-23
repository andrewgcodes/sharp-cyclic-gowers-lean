import OrdersCapacityClock

/-! A fixed finite set covers all the possible signed sums
in a single column, regardless of the number of letters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}
variable (A : Chart.Data n K C Z) {l : ℕ}

def columnSet (H l : ℕ) : Finset (Row r) :=
  (Icc (-(2:ℤ)^H) (2^H) ×ˢ fineSet A H ×ˢ offsets r (H+l)).image
    (fun z => pack z.1 z.2.1 z.2.2)

def columnCost (r n H l : ℕ) := H+2+((n+H+1+2)*r+(H+l+2)*r)

theorem column_card (H l : ℕ) :
    (columnSet A H l).card ≤ p * 2^(columnCost r n H l) := by
  have hc : (Icc (-(2:ℤ)^H) (2^H)).card ≤ 2^(H+2) := by
    rw [Int.card_Icc,pow_add]
    have h : (0:ℤ) < 2^H := by positivity
    have h₁ : ((2^H:ℕ):ℤ) = 2^H := by push_cast; rfl
    omega
  apply card_image_le.trans
  rw [card_product,card_product]
  refine (Nat.mul_le_mul hc (Nat.mul_le_mul (fine_card A H) offsets_card)).trans_eq ?_
  rw [columnCost,pow_add _ (H+2),pow_add _ ((n+H+1+2)*r)]
  ring

theorem column_mem (hz : Lifts n Z) (hc : C^9 ≤ 2^l)
    (x : I → ZMod p) (ok : I → Prop) (w : I → ℤ) (hw : cost w ≤ 2^H) :
    eval (fun i => coordinate A (x i) (ok i)) w ∈ columnSet A H l := by
  rw [coordinate_sum]
  exact mem_image.mpr ⟨(_,_,_),mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (abs_sum hw)),
    mem_product.mpr ⟨fine_mem A hz x _ ((weights_le w ok).trans hw),coarse_mem A hc x hw⟩⟩,rfl⟩

#print axioms column_card
#print axioms column_mem
end Cyclic.Orders.Joint.Capacity
end
