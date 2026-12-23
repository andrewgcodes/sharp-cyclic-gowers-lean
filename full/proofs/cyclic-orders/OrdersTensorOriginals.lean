import OrdersTensorSlots

/-! Every original block discrepancy is integral.
The varying slot uses the affine coarse identity, and
the remaining slots use integrality of the actual coarse
labels with the complementary pair discrepancies. -/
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


lemma Sheet.Ordinary.coarse_freiman (h : S.Ordinary D) (i : Fin 3) (j : Fin (1+S.d+S.d)) :
    Freiman (used D i) (fun x => S.coarseSlot x j) := by
  intro a b c d ha hb hc hd he
  have hf : S.X a + S.X b = S.X c + S.X d := h i none a b c d ha hb hc hd he
  have hg := congrArg S.C hf
  rw [map_add,map_add] at hg
  cases j using Fin.addCases with
  | left k => simp only [Sheet.coarseSlot,collect,Fin.append_left]
  | right k =>
    simp only [Sheet.coarseSlot,collect,Fin.append_right]
    exact congrFun hg k

lemma Sheet.Prepared.old_integral [NeZero p] (h : S.Prepared D F n r q a)
    (hu : Quad (D ∘ point i x y) u) (j : Fin 3) (k : Fin (1+S.d+S.d)) :
    integral (S.prev (alt4 (S.mixedInput ∘ point i x y) u) j k) := by
  have he : S.prev (alt4 (S.mixedInput ∘ point i x y) u) j k =
      alt4 ((S.old j).term j (fun t => S.coarseSlot t k) ∘ point i x y) u := by
    simp only [alt4,map_sub,map_add,Pi.sub_apply,Pi.add_apply,Function.comp_apply,
      Sheet.mixedInput,Sheet.prev_stack,Opposite.term]
  rw [he]
  by_cases hne : i=j
  · subst j
    rw [(S.old i).vary (h.ordinary.coarse_freiman i k) hu]
    exact Coord.integral_zero
  rw [(S.old j).fixed hne]
  exact int_product ((h.bounded.coarse_slot _).1 k)
    (Opposite.line_bound (h.bounded.oldOK j) (h.ordinary.old_pair j) hu hne).2

#print axioms Sheet.Ordinary.coarse_freiman
#print axioms Sheet.Prepared.old_integral

end Cyclic.Orders.Joint.Response
end
