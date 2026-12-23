import OrdersCapacityRange

/-! The short coordinates are the image of the ordinary
lift under the fine mask. Integer projection is exact on
every word, so rounding incurs no further choice. -/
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

theorem sum_lands {χ : Fin r → ZMod p} (hz : Lifts n Z)
    (hc : ∀ x, (x,Z x) ∈ graph χ) (x : I → ZMod p)
    (w : I → ℤ) (hw : cost w ≤ 2^H) :
    eval (Z ∘ x) w ∈ candidates Z (n+H+1) := by
  have he : (eval x w,eval (Z ∘ x) w) = ∑ i, w i • (x i,Z (x i)) := by
    apply Prod.ext <;> simp [eval,Prod.fst_sum,Prod.snd_sum]
  apply lands hz hc (eval x w)
  · rw [he]
    exact (graph χ).sum_mem (fun i _ => (graph χ).zsmul_mem (hc (x i)) _)
  rw [Nat.add_comm n H]
  exact Menu.eval_bounded (fun i _ => hz.bound _) hw

variable (A : Chart.Data n K C Z)

def lower (x : Vec r) : Coeff r := fun i => ⌊NearFour.ShortGrid.mask A.axis C A.dual x i⌋

theorem read (x : I → ZMod p) (w : I → ℤ) :
    eval (A.fine ∘ x) w = lower A (eval (Z ∘ x) w) := by
  funext i
  have hh :
      ((eval (A.fine ∘ x) w i):ℝ) =
      NearFour.ShortGrid.mask A.axis C A.dual (eval (Z ∘ x) w) i := by
    simp only [eval,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,
      Function.comp_apply,Chart.Data.fine,← A.parts.readout]
    simp [zsmul_eq_mul]
  exact (Int.floor_intCast _).symm.trans (congrArg Int.floor hh)

def fineSet (A : Chart.Data n K C Z) (H : ℕ) :=
  (candidates Z (n+H+1)).image (lower A)

theorem fine_card (H : ℕ) :
    (fineSet A H).card ≤ p * 2^((n+H+1+2)*r) :=
  card_image_le.trans (card_candidates Z)

theorem fine_mem (hz : Lifts n Z) (x : I → ZMod p)
    (w : I → ℤ) (hw : cost w ≤ 2^H) :
    eval (A.fine ∘ x) w ∈ fineSet A H :=
  mem_image.mpr ⟨_,sum_lands hz A.graph_lift x w hw,(read A x w).symm⟩

#print axioms fine_card
#print axioms fine_mem
end Cyclic.Orders.Joint.Capacity
end
