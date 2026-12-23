import OrdersResidueReferences

/-! Pull the reference choice back to the original
triple order. Both endpoints stay in the original domain. -/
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


open Return.Anchored.Plan.Packet (point)
open TripleSlope (companion)
variable {K : Type} {tag : ZMod p → K}

def replace (i : Fin 3) (tag : ZMod p → K) (f : K → ZMod p) (x : Point (ZMod p)) :=
  point i (companion i x).1 (companion i x).2 (f (tag (entry i x)))

def marked (D : Point (ZMod p) → Prop) (i : Fin 3)
    (tag : ZMod p → K) (f : K → ZMod p) (x : Point (ZMod p)) :=
  D x ∧ D (replace i tag f x)

theorem replace_one (tag : ZMod p → K) (i : Fin 3) (hp : eps v ≤ pr D) :
    ∃ f : K → ZMod p, (∀ x, tag (f (tag x)) = tag x) ∧
      eps (v*2) ≤ pr (marked D i tag f) := by
  let E := fun x (y : ZMod p × ZMod p) => D (point i y.1 y.2 x)
  obtain ⟨f,hf,ht⟩ := reference tag E (hp.trans_eq (Cube.pr_equiv (turn i) D).symm)
  refine ⟨f,hf,?_⟩
  rw [← Cube.pr_equiv (turn i) (marked D i tag f)]
  refine ht.trans (Cube.pr_mono ?_)
  intro z hz
  refine ⟨hz.1,?_⟩
  rw [replace,companion,entry,Equiv.symm_apply_apply]
  exact hz.2

#print axioms replace_one
end Refine
end Cyclic.Orders.Joint.Response
end
