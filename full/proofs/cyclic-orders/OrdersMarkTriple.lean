import OrdersMarkSide

/-! Intersect the stable restrictions in the three directions.
The total loss is linear in the original lift cost. -/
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



theorem triple (hz : Lifts n X) (hs : StableGrid n X) (hp : eps v ≤ pr D) :
    ∃ S, (∀ z, S z → D z) ∧ eps (v+12*n+12) ≤ pr S ∧ ∀ i, Good X n S i := by
  obtain ⟨S₀,h₀,he₀,hx⟩ := side hz hs 0 hp
  obtain ⟨S₁,h₁,he₁,hy⟩ := side hz hs 1 he₀
  obtain ⟨S₂,h₂,he₂,hz'⟩ := side hz hs 2 he₁
  refine ⟨S₂,fun z h => h₀ z (h₁ z (h₂ z h)),(eps_le ?_).trans he₂,?_⟩
  · omega
  intro i
  fin_cases i
  · exact (hx.restrict h₁).restrict h₂
  · exact hy.restrict h₂
  exact hz'

#print axioms triple
end Refine
end Cyclic.Orders.Joint.Response
end
