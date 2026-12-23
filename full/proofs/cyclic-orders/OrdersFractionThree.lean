import OrdersFractionRestore

/-! Impose all three reductions on one common
triple graph. The initial domain pays the three completion
costs successively. Earlier certificates restrict unchanged. -/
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
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
open Reclose (Retraction)
open Tall (labelExp wordExp entropyExp)
variable {S} [Tall.Scale] {i : Fin 3} {E : Point (ZMod p) → Prop} {A B t : ℕ}
    {w : ℕ} {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}


variable (S) in
def Sheet.Fractional (W : ∀ i, Submodule ℝ (Vec (S.newWidth i))) (J : ∀ i, Retraction (W i))
    (B t : ℕ) (E : Point (ZMod p) → Prop) :=
  ∀ i, (S.slope i).lower.Fractional (J i) B t E i

set_option maxHeartbeats 2400000 in
theorem fraction_three (A : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, A ≤ B ∧ ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], N ≤ p →
    ∀ {S : Sheet p} {D : Point (ZMod p) → Prop} {q a w : ℕ}
      {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
      (J : ∀ i, Retraction (S.kernelAt γ U w i)),
    S.Bounded D (A*t^labelExp) (A*t^wordExp) q a → eps (A*t^labelExp) ≤ pr D →
    S.Projected γ U w D →
    ∃ E, (∀ x, E x → D x) ∧ eps (B*t^labelExp) ≤ pr E ∧
      S.Fractional (S.kernelAt γ U w) J B t E := by
  obtain ⟨K,hK,h₀⟩ := fraction_slot A hA
  obtain ⟨L,hL,h₁⟩ := fraction_slot K (hA.trans hK)
  obtain ⟨B,hB,h₂⟩ := fraction_slot L (hA.trans (hK.trans hL))
  refine ⟨B,hK.trans (hL.trans hB),fun t ht => ?_⟩
  obtain ⟨N₀,f₀⟩ := h₀ t ht
  obtain ⟨N₁,f₁⟩ := h₁ t ht
  obtain ⟨N₂,f₂⟩ := h₂ t ht
  refine ⟨max N₀ (max N₁ N₂),?_⟩
  intro p _ hp S D q a w γ U J h hd hr
  obtain ⟨hp₀,hp₁,hp₂⟩ := (show N₀ ≤ p ∧ N₁ ≤ p ∧ N₂ ≤ p by simpa only [max_le_iff] using hp)
  have hs (j) : Separate (fun z => shadow D j z.1 z.2) ((S.slope j).lower.remainder (J j)) :=
    hr.remainder j (J j)
  obtain ⟨D₀,e₀,m₀,c₀⟩ := f₀ hp₀ (J 0) 0 hd (h.newOK 0) (h.newRank 0) (hs 0)
  obtain ⟨D₁,e₁,m₁,c₁⟩ := f₁ hp₁ (J 1) 1 m₀
    ((h.newOK 1).mono (Nat.mul_le_mul_right _ hK) e₀)
    ((h.newRank 1).trans (Nat.mul_le_mul_right _ hK))
    (Fraction.restrict_pair (hs 1) (shadow_mono e₀ 1))
  have e₀₁ : ∀ x, D₁ x → D x := fun x hx => e₀ x (e₁ x hx)
  obtain ⟨E,e₂,m₂,c₂⟩ := f₂ hp₂ (J 2) 2 m₁
    ((h.newOK 2).mono (Nat.mul_le_mul_right _ (hK.trans hL)) e₀₁)
    ((h.newRank 2).trans (Nat.mul_le_mul_right _ (hK.trans hL)))
    (Fraction.restrict_pair (hs 2) (shadow_mono e₀₁ 2))
  refine ⟨E,fun x hx => e₀₁ x (e₂ x hx),m₂,?_⟩
  intro j
  fin_cases j
  · exact c₀.mono (hL.trans hB) (fun x hx => e₁ x (e₂ x hx))
  · exact c₁.mono hB e₂
  · exact c₂

#print axioms fraction_three

end Cyclic.Orders.Joint.Response
end
