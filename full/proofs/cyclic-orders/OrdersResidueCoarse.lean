import OrdersResiduePath

/-! Collapse the remainder along the three-step path. The
number of distinct coarse classes never enters the density
or radius loss. -/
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

open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
variable {G : Type} [AddCommGroup G] {m r : ℕ}
    {f : Point (ZMod p) → G} {π : Vec d →+ G}

theorem collapse (tag : ZMod p → Coeff r) (hp : eps v ≤ pr D)
    (hc : ∀ i, Preserve.Fixed π m D tag f i) :
    ∃ (S : Point (ZMod p) → Prop) (g : Point (Coeff r) → G),
      (∀ x, S x → D x) ∧ eps (8*v) ≤ pr S ∧
      (∀ x, S x → Close π (2^(m+2)) (f x-g (tags tag x))) ∧
      ∀ x, S x → ∃ y, D y ∧ tags tag y = tags tag x ∧ f y = g (tags tag x) := by
  obtain ⟨a,b,c,ha,hb,he,S,hμ,h⟩ := through tag hp
  refine ⟨S,f ∘ sectionAt a b c,fun x hx => (h x hx).1,hμ,?_,?_⟩
  · intro x hx
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h x hx
    have t₀ := hc 0 _ _ h₀ h₁ rfl (ha x.1).symm
    have t₁ := hc 1 _ _ h₁ h₂ rfl (hb x.2.1).symm
    have t₂ := hc 2 _ _ h₂ h₃ rfl (he x.2.2).symm
    have hh := (t₀.add t₁).add t₂
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at hh
    refine hh.mono ?_
    rw [pow_add]
    linarith only [show (0:ℝ) < 2^m by positivity]
  intro x hx
  refine ⟨sectionAt a b c (tags tag x),(h x hx).2.2.2,?_,rfl⟩
  simp only [tags,sectionAt,ha,hb,he]

#print axioms collapse
end Refine
end Cyclic.Orders.Joint.Response
end
