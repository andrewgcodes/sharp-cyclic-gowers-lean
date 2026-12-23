import OrdersAgreementDefs

/-! In a vertex expansion each coefficient is a genuine total
nil-polynomial. Its choice may depend on the entire cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] [Fintype H]

def VertexExpansion (k j B : ℕ) (η : ℝ) (g : H → ℝ) : Prop :=
  ∃ S : Finset (H → ℝ), S.card ≤ 2^B ∧ (∀ f ∈ S, NP j B f) ∧
    Cube.pr (fun x : Params k H => ¬ ∃ A : Word k → H → ℝ, (∀ w, A w ∈ S) ∧
      alt (fun w => g (slot w x)) = ∑ w, A w (slot w x)) ≤ η

theorem VertexExpansion.mono {k j B C : ℕ} {η ε : ℝ} {g : H → ℝ}
    (h : VertexExpansion k j B η g) (hc : B ≤ C) (he : η ≤ ε) :
    VertexExpansion k j C ε g := by
  obtain ⟨S,hs,hp,hx⟩ := h
  exact ⟨S,hs.trans (Nat.pow_le_pow_right (by decide) hc),
    fun f hf => (hp f hf).mono hc,hx.trans he⟩

end Cyclic.Orders.Agreement
end
