import OrdersTensorCorrect

/-! A line in direction i leaves the pair opposite
i unchanged. In each other pair it varies a single argument.
Keep the ordered arguments explicit in all six cases. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {S} {i : Fin 3}
    {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
variable {j : Fin 3} {x y : ZMod p} {u : Point (ZMod p)} {P : Opposite p r}


def Opposite.line (P : Opposite p r) (i j : Fin 3) (x y : ZMod p) (u : Point (ZMod p)) :=
  alt4 (P.H ∘ companion j ∘ point i x y) u

set_option maxHeartbeats 2400000 in
lemma Opposite.line_bound (hv : P.Valid n D j) (ho : P.Ordinary D j)
    (hu : Quad (D ∘ point i x y) u) (hne : i ≠ j) :
    ‖P.line i j x y u‖ ≤ 2^(n+2) ∧ integral (P.line i j x y u) := by
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact hv.left_discrepancy (u:=u) (i:=1) ho (y:=y)
      (Alternating.weaken hu (fun t ht => ⟨x,ht⟩))
  · exact hv.left_discrepancy (u:=u) (i:=2) ho (y:=x)
      (Alternating.weaken hu (fun t ht => ⟨y,ht⟩))
  · exact hv.left_discrepancy (u:=u) (i:=0) ho (y:=y)
      (Alternating.weaken hu (fun t ht => ⟨x,ht⟩))
  · exact (hne rfl).elim
  · exact hv.right_discrepancy (u:=u) (i:=2) ho (x:=x)
      (Alternating.weaken hu (fun t ht => ⟨y,ht⟩))
  · exact hv.right_discrepancy (u:=u) (i:=0) ho (x:=y)
      (Alternating.weaken hu (fun t ht => ⟨x,ht⟩))
  · exact hv.right_discrepancy (u:=u) (i:=1) ho (x:=x)
      (Alternating.weaken hu (fun t ht => ⟨y,ht⟩))
  · exact (hne rfl).elim

lemma slot_fixed (hne : i ≠ j) (x y t : ZMod p) :
    entry j (point i x y t) = entry j (point i x y 0) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hne rfl).elim

lemma slot_first (i : Fin 3) (x y t : ZMod p) :
    entry (left i) (point i x y t) = x := by fin_cases i <;> rfl

lemma slot_second (i : Fin 3) (x y t : ZMod p) :
    entry (right i) (point i x y t) = y := by fin_cases i <;> rfl

lemma other_first (i : Fin 3) : i ≠ left i := by fin_cases i <;> decide

lemma other_second (i : Fin 3) : i ≠ right i := by fin_cases i <;> decide

#print axioms Opposite.line_bound
#print axioms slot_fixed
#print axioms slot_first
#print axioms slot_second

end Cyclic.Orders.Joint.Response
end
