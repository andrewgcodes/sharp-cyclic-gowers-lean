import OrdersBothInternal

/-! Every line either moves the selected axis, the first
coordinate of its companion, or the second. These are the
only configurations used by the evaluation step. -/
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

omit [NeZero p] in
theorem paths (i j : Fin 3) (a b : ZMod p) :
    j = i ∨ (∃ z x, point j a b = fun y => point i y z x) ∨
      (∃ z x, point j a b = fun y => point i z y x) := by
  fin_cases i <;> fin_cases j <;>
    first | exact .inl rfl | exact .inr (.inl ⟨a,b,rfl⟩) | exact .inr (.inl ⟨b,a,rfl⟩)
          | exact .inr (.inr ⟨a,b,rfl⟩) | exact .inr (.inr ⟨b,a,rfl⟩)

omit [NeZero p] in
theorem all_paths (f : Point (ZMod p) → G) (i : Fin 3)
    (h₀ : ∀ a b q, Quad (D ∘ point i a b) q → Close π (2^m) (alt4 (f ∘ point i a b) q))
    (h₁ : ∀ z x q, Quad (fun y => D (point i y z x)) q →
      Close π (2^m) (alt4 (fun y => f (point i y z x)) q))
    (h₂ : ∀ z x q, Quad (fun y => D (point i z y x)) q →
      Close π (2^m) (alt4 (fun y => f (point i z y x)) q)) :
    Inside π m D f := by
  intro j a b q hq
  rcases paths i j a b with h|⟨z,x,h⟩|⟨z,x,h⟩
  · subst j;exact h₀ _ _ _ hq
  · rw [h] at hq ⊢
    exact h₁ z x q hq
  rw [h] at hq ⊢
  exact h₂ z x q hq

#print axioms all_paths
end Refine
end Cyclic.Orders.Joint.Response
end
