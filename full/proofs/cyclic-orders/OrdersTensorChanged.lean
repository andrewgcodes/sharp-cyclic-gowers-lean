import OrdersTensorReplacement

/-! The old coordinate change is integral.
Every new block change factors into the original visible
vector times one integral weak vector fixed on the opposite
pair. -/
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
open Reclose (Retraction Tube shear turns)
open NearFour.Exact.KernelGrid (cast cast_surj)
open Refine (shadow)
variable {S} (P : ∀ i, Submodule ℝ (Vec (S.newWidth i))) (R : ∀ i, Retraction (P i))


lemma Sheet.Bounded.old_change [NeZero p] (h : S.Bounded D n r q a)
    {x : Point (ZMod p)} (hx : D x) (i : Fin 3) (j : Fin (1+S.d+S.d)) :
    integral (S.prev (S.mixedInput x - S.repaired P R x) i j) := by
  rw [map_sub,Sheet.mixedInput,Sheet.repaired,Sheet.prev_stack,Sheet.prev_stack,
    Pi.sub_apply,Pi.sub_apply,← smul_sub]
  exact int_product ((h.coarse_slot _).1 j) ((h.oldOK i).residue (present_pair hx i))

lemma Sheet.Bounded.new_change [NeZero p] (h : S.Bounded D n r q a)
    {x : Point (ZMod p)} (hx : D x) (i : Fin 3) :
    ∃ z : Fin (S.newWidth i) → ℤ, cast (S.newWidth i) z ∈ P i ∧ ∀ j,
      S.nextRow i j (S.mixedInput x - S.repaired P R x) =
        S.X (entry i x) j • cast (S.newWidth i) z := by
  obtain ⟨hi,hw⟩ := (h.newOK i).repair (R i) (u:=companion i x) (present_pair hx i)
  obtain ⟨z,hz⟩ := cast_surj hi
  refine ⟨z,by rwa [hz],?_⟩
  intro j
  rw [map_sub,Sheet.mixedInput,Sheet.repaired,Sheet.next_stack,Sheet.next_stack,hz,smul_sub]

#print axioms Sheet.Bounded.old_change
#print axioms Sheet.Bounded.new_change

end Cyclic.Orders.Joint.Response
end
