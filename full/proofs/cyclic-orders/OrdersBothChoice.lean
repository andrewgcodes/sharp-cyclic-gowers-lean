import OrdersBothResults

/-! Combine the two chosen plane families by imposing the
second set of fits on the actual first restriction. -/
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
    {π : E →+ G} {g : ZMod p → ZMod p → G}
    {m a b c w r s V : ℕ}
def Obtain (A : Frame p i j l) (π : E →+ G) (D : Point (ZMod p) → Prop)
    (g : ZMod p → ZMod p → G) (a v m : ℕ) :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^a ∧ ∃ T : Point (ZMod p) → Prop, (∀ z, T z → D z) ∧
    eps v ≤ pr T ∧ Result A π m T (fun x y => q • g x y)

theorem both (h₁ : Obtain (front p i) π D g a v m)
    (h₂ : ∀ T : Point (ZMod p) → Prop, (∀ z, T z → D z) → eps v ≤ pr T →
      Obtain (back p i) π T g b w s) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(a+b) ∧ ∃ S : Point (ZMod p) → Prop,
      (∀ z, S z → D z) ∧ eps w ≤ pr S ∧ Chosen π (max (b+m) (a+s)) S i (fun x y => q • g x y) := by
  refine join (v:=v) ?_ ?_
  · obtain ⟨q,hq,hq',T,hT,hp,he⟩ := h₁
    exact ⟨q,hq,hq',T,hT,hp,he.front⟩
  intro T hT hp
  obtain ⟨q,hq,hq',S,hS,hμ,he⟩ := h₂ T hT hp
  exact ⟨q,hq,hq',S,hS,hμ,he.back⟩

#print axioms both
end Refine
end Cyclic.Orders.Joint.Response
end
