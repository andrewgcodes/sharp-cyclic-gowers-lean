import OrdersResidueReplace

/-! Three successive reference cuts give a path inside
the initial set to a point determined only by the coarse tuple. -/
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

def tags (tag : ZMod p → K) (x : Point (ZMod p)) : Point K :=
  (tag x.1,tag x.2.1,tag x.2.2)

def sectionAt (f g h : K → ZMod p) (z : Point K) : Point (ZMod p) :=
  (f z.1,g z.2.1,h z.2.2)

theorem through (tag : ZMod p → K) (hp : eps v ≤ pr D) :
    ∃ (f g h : K → ZMod p), (∀ x, tag (f (tag x)) = tag x) ∧
      (∀ x, tag (g (tag x)) = tag x) ∧ (∀ x, tag (h (tag x)) = tag x) ∧
      ∃ S, eps (8*v) ≤ pr S ∧ ∀ x, S x →
        D x ∧ D (f (tag x.1),x.2) ∧ D (f (tag x.1),g (tag x.2.1),x.2.2) ∧
          D (sectionAt f g h (tags tag x)) := by
  obtain ⟨f,hf,h₁⟩ := replace_one tag 0 hp
  obtain ⟨g,hg,h₂⟩ := replace_one tag 1 h₁
  obtain ⟨h,hh,h₃⟩ := replace_one tag 2 h₂
  rw [show v*2*2*2=8*v by ring] at h₃
  refine ⟨f,g,h,hf,hg,hh,_,h₃,fun x hx => ?_⟩
  exact ⟨hx.1.1.1,hx.1.1.2,hx.1.2.2,hx.2.2.2⟩

#print axioms through
end Refine
end Cyclic.Orders.Joint.Response
end
