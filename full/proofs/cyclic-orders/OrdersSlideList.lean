import OrdersSlideRecovery
import OrdersGateScalar

/-! Combine readouts arithmetically. The new coordinates and
the restored columns are both genuine lifts from the original
inputs, with one common size bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {N R r d : ℕ}

def Listed (A : I → Z m) (F : I → ℝ) (b d : ℕ) : Prop :=
  ∃ (B : Vec d) (v : I → Vec d) (L : Fin d → Z m →+ ℝ),
    (∀ i j, |v i j| ≤ (2:ℝ)^b) ∧
    (∀ i j, quotient (v i j) = quotient (L j (A i))) ∧
    ∀ i, F i = ∑ j, B j * v i j

omit [Fintype I] in
theorem Listed.add {H : I → ℝ} (h : Listed A F n d) (h' : Listed A H n r) :
    Listed A (fun i => F i + H i) n (d+r) := by
  obtain ⟨B,v,L,hv,hL,hB⟩ := h
  obtain ⟨B',v',L',hv',hL',hB'⟩ := h'
  refine ⟨Fin.append B B',fun i => Fin.append (v i) (v' i),Fin.append L L',?_,?_,?_⟩ <;> dsimp only
  · intro i j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left];exact hv i l
    rw [Fin.append_right];exact hv' i l
  · intro i j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left,Fin.append_left];exact hL i l
    rw [Fin.append_right,Fin.append_right];exact hL' i l
  intro i
  rw [hB,hB',Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

#print axioms Listed.add
end Cyclic.Orders.Joint.Slide
end
