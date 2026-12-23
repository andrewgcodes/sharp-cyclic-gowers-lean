import OrdersCapacityFull

/-! An integral clock row. Only its residue is needed, so
choose the ordinary representatives of the basis moves. -/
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
variable (A : Chart.Data n K C Z)

def clockRow (A : Chart.Data n K C Z) (y : ZMod p) :=
  pack (-(y.val:ℤ)) (fun i => (Chart.walk C A.axis A.move i).val) (fun i => (A.move i).val)

def anchor (r : ℕ) := ((0 : Fin 1).castAdd r).castAdd r

lemma coordinate_anchor (x : ZMod p) (w : Prop) :
    coordinate A x w (anchor r) = 1 := by
  simp only [coordinate,pack,anchor,Fin.append_left]

lemma pack_product (a b : ℤ) (x y z w : Coeff r) :
    ∑ i, pack a x y i * pack b z w i =
      a*b+(∑ i, x i*z i)+(∑ i,y i*w i) := by
  rw [Fin.sum_univ_add (a:=1+r) (b:=r),Fin.sum_univ_add (a:=1) (b:=r)]
  simp only [pack,Fin.append_left,Fin.append_right,Fin.sum_univ_one]

lemma move_eq (hi : ∃ i, A.χ i = 1) (x : ZMod p) :
    NearFour.ShortGrid.combine A.move (A.coarse x) + A.clock (A.fine x) = x := by
  obtain ⟨i,hi⟩ := hi
  have h₁ := NearFour.ShortGrid.combine_mem A.step (A.coarse x)
  have h₂ := Chart.graph_col C A.step (A.fine x)
  have h₃ := (graph A.χ).add_mem h₁ h₂
  have h₄ : (NearFour.ShortGrid.combine A.move (A.coarse x) + A.clock (A.fine x),Z x) ∈
      graph A.χ := by
    rw [A.parts.eq]
    exact h₃
  obtain ⟨m,hm,hm'⟩ := h₄ i
  obtain ⟨l,hl,hl'⟩ := A.graph_lift x i
  change (p:ℝ)*Z x i = (m:ℝ) at hm
  change (p:ℝ)*Z x i = (l:ℝ) at hl
  have h : m = l := Int.cast_injective (α:=ℝ) (hm.symm.trans hl)
  rw [hi,one_mul,h] at hm'
  rw [hi,one_mul] at hl'
  exact hm'.symm.trans hl'

theorem tick (hi : ∃ i, A.χ i = 1) (x y : ZMod p) :
    ((∑ i, clockRow A y i * coordinate A x True i : ℤ) : ZMod p) = x-y := by
  rw [clockRow,coordinate,if_pos trivial,pack_product]
  conv_rhs => lhs; rw [← move_eq A hi x]
  simp only [Chart.Data.clock,NearFour.ShortGrid.combine_apply,Int.cast_add,Int.cast_neg,
    Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_sum,Int.cast_mul,mul_one,zsmul_eq_mul]
  rw [show (∑ i, Chart.walk C A.axis A.move i * (A.fine x i:ZMod p)) =
    ∑ i, (A.fine x i:ZMod p)*Chart.walk C A.axis A.move i from sum_congr rfl fun _ _ => mul_comm ..,
    show (∑ i, A.move i*(A.coarse x i:ZMod p)) =
    ∑ i, (A.coarse x i:ZMod p)*A.move i from sum_congr rfl fun _ _ => mul_comm ..]
  abel

#print axioms tick
end Cyclic.Orders.Joint.Capacity
end
