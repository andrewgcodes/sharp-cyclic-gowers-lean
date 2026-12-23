import OrdersCrossingSources

/-! A coordinate pulled back through a call remains
fixed or moves with the original slope. The common
integer box increases by at most three bits. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}


lemma LinesIn.last (h : LinesIn U L x y v w) :
    Along U L x y (lastStep v) (lastStep w) :=
  h (((finRotate (r+1)).symm 0).succ)

variable [Fact (Nat.Prime p)]

lemma LinesIn.at_location (h : LinesIn U L x y v w) (hd : recorded U d q)
    (hn : N ≤ 2^L) (a : ColumnSite N) :
    Along U (L+1) x y (location d q v a) (location d q w a) := by
  have hq : q ∈ Set.range U := hd _ (by simp [sources])
  rcases a with _ | (_ | l)
  · exact (h 0).translate (listed hq)
  · exact Along.fixed (listed hq)
  exact Along.fixed (hd.probe hn l)

theorem LinesIn.call (h : LinesIn U L x y v w) (hd : recorded U d q)
    (ht : T ≤ 2^L) (hn : N ≤ 2^L) (a : Call T N) :
    LinesIn U (L+3) x y (callAt d q a v) (callAt d q a w) := by
  have h' := h.mono (show L ≤ L+3 by omega)
  have hu : d.2.2.1 ∈ Set.range U := hd _ (by simp [sources])
  have hs : d.1 ∈ Set.range U := hd _ (by simp [sources])
  rcases a with ⟨z,b⟩ | ⟨l,j,b⟩
  · refine h'.old ((h.at_location hd hn z).mono (show L+1 ≤ L+3 by omega)) ?_
    cases b
    · exact Along.fixed (listed hu)
    exact (h.last.translate (listed hu)).mono (by omega)
  cases b
  · exact h'.old (Along.fixed (listed hs)) (Along.fixed (hd.sample_shift ht hn l j))
  have he := h.last.translate (listed hs)
  rw [add_comm d.1 (lastStep v),add_comm d.1 (lastStep w)] at he
  exact h'.old (he.mono (by omega)) ((Along.fixed (hd.sample ht hn l j)).mono (by omega))

#print axioms LinesIn.last
#print axioms LinesIn.at_location
#print axioms LinesIn.call

end Cyclic.Orders.Joint.Crossing
end
