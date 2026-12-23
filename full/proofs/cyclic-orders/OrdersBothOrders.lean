import OrdersMarkFit

/-! Fix the two orders of the complementary pair once and
for all. Each corresponding family of planes keeps the same
projection onto that pair. -/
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
open TripleSlope (companion)

def left (i : Fin 3) := ![(1:Fin 3),0,0] i
def right (i : Fin 3) := ![(2:Fin 3),2,1] i

def front (p : ℕ) (i : Fin 3) : Frame p i (left i) (right i) where
  path z x y := point i y z x
  panel z := by
    fin_cases i <;> refine ⟨by decide,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,?_⟩
    all_goals first | (intro r;fin_cases r <;> decide) | exact .inl (by intros;rfl) | exact .inr (by intros;rfl)

def back (p : ℕ) (i : Fin 3) : Frame p i (right i) (left i) where
  path z x y := point i z y x
  panel z := by
    fin_cases i <;> refine ⟨by decide,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,?_⟩
    all_goals first | (intro r;fin_cases r <;> decide) | exact .inl (by intros;rfl) | exact .inr (by intros;rfl)

def shadow (D : Point (ZMod p) → Prop) (i : Fin 3) (a b : ZMod p) :=
  ∃ x, D (point i a b x)

omit [NeZero p] in
lemma order (i : Fin 3) (x y z : ZMod p) :
    companion i ((front p i).path z x y) = (y,z) ∧
    companion i ((back p i).path z x y) = (z,y) :=
  ⟨(TripleSlope.on_line i (y,z) x).1,(TripleSlope.on_line i (z,y) x).1⟩

#print axioms front
#print axioms back
#print axioms order
end Refine
end Cyclic.Orders.Joint.Response
end
