import OrdersTensorDiscrepancy

/-! Factor the alternating sum of a product into
the unchanged real coordinate and the integer discrepancy
of the opposite pair. In the moving slot the entire product
has zero alternating sum. -/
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


def Opposite.term (P : Opposite p r) (j : Fin 3) (z : ZMod p → ℝ) (x : Point (ZMod p)) :=
  z (entry j x) • P.H (companion j x)

lemma Opposite.vary (P : Opposite p r) {z : ZMod p → ℝ} (hz : Freiman (used D i) z)
    (hu : Quad (D ∘ point i x y) u) :
    alt4 (P.term i z ∘ point i x y) u = 0 := by
  have he : P.term i z ∘ point i x y = fun t => z t • P.H (x,y) := by
    funext t
    rw [Function.comp_apply,Opposite.term,(TripleSlope.on_line i (x,y) t).1,
      (TripleSlope.on_line i (x,y) t).2]
  have h : Quad (used D i) u := Alternating.weaken hu
    (fun t ht => ⟨_,ht,(TripleSlope.on_line i (x,y) t).2⟩)
  rw [he,alt4,← add_smul,← sub_smul,← sub_smul]
  exact (congrArg (fun w : ℝ => w • P.H (x,y)) (Alternating.zero hz h)).trans (zero_smul _ _)

lemma Opposite.fixed (P : Opposite p r) (hne : i ≠ j) (z : ZMod p → ℝ)
    (x y : ZMod p) (u : Point (ZMod p)) :
    alt4 (P.term j z ∘ point i x y) u =
      z (entry j (point i x y 0)) • P.line i j x y u := by
  have he : P.term j z ∘ point i x y = fun t =>
      z (entry j (point i x y 0)) • (P.H ∘ companion j ∘ point i x y) t := by
    funext t
    simp only [Function.comp_apply,Opposite.term,slot_fixed hne x y t]
  rw [he,Opposite.line,alt4,alt4,smul_sub,smul_sub,smul_add]

lemma Sheet.Ordinary.visible (h : S.Ordinary D) (i : Fin 3) (j : Fin S.d) :
    Freiman (used D i) (fun x => S.X x j) :=
  fun _ _ _ _ hx hy hz hw he => congrFun (h i none _ _ _ _ hx hy hz hw he) j

#print axioms Opposite.vary
#print axioms Opposite.fixed
#print axioms Sheet.Ordinary.visible

end Cyclic.Orders.Joint.Response
end
