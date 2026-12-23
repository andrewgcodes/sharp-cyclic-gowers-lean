import OrdersBothPaths

/-! The contribution on its own axis has exact Freiman
differences because the companion pair is unchanged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point Panel)
open TripleSlope (companion entry)
open NearFour.Metric (Close)
open Joint.Scale (projected bundle)
open NearFour.ShortGrid (Coeff)
variable {i j l : Fin 3} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {g : ZMod p → ZMod p → G} {m : ℕ}

variable {a K C : ℕ} {Z : ZMod p → Vec d} (A : Joint.Chart.Data n K C Z)
variable {B : ZMod p × ZMod p → Coeff d →+ G}

def ordinary (i : Fin 3) (B : ZMod p × ZMod p → Coeff d →+ G) (x : Point (ZMod p)) :=
  B (companion i x) (A.fine (entry i x))

def column (B : ZMod p × ZMod p → Coeff d →+ G) (x y : ZMod p) := A.pack (B (x,y))

theorem at_point (i : Fin 3) (B : ZMod p × ZMod p → Coeff d →+ G) (x y t : ZMod p) :
    ordinary A i B (point i x y t) = B (x,y) (A.fine t) := by
  obtain ⟨hc,he⟩ := TripleSlope.on_line i (x,y) t
  rw [ordinary,hc,he]

theorem own (hz : Good Z n D i) (x y : ZMod p) (q : Point (ZMod p))
    (hq : Quad (D ∘ point i x y) q) :
    alt4 (ordinary A i B ∘ point i x y) q = 0 := by
  have hv : Quad (used D i) q := Alternating.weaken hq
    (fun t ht => ⟨_,ht,(TripleSlope.on_line i (x,y) t).2⟩)
  have he := Alternating.zero hz.1 hv
  have ha : alt4 A.fine q = 0 := by
    funext j
    apply Int.cast_injective (α:=ℝ)
    simp only [Joint.Chart.Data.fine,alt4,Pi.sub_apply,Pi.add_apply,Int.cast_add,
      Int.cast_sub,Pi.zero_apply,Int.cast_zero,A.parts.readout]
    have hh := congrArg (NearFour.ShortGrid.mask A.axis C A.dual) he
    simp only [alt4,map_add,map_sub,map_zero] at hh
    exact congrFun hh j
  simp only [alt4,Function.comp_apply,at_point]
  rw [← map_add,← map_sub,← map_sub]
  exact (congrArg (B (x,y)) ha).trans (map_zero _)

#print axioms own
end Refine
end Cyclic.Orders.Joint.Response
end
