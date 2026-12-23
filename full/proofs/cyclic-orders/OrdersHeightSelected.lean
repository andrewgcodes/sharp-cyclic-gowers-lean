import OrdersHeightRepresentative

/-! Apply the scalar sheet directly to the originally
selected frequency. The frequency is never chosen again,
and each retained triple keeps its original Fourier mass. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset Gowers
open Gowers.Glue (unit X)
open NearFour (Freiman)
open Response (Point Separate3 toSteps Sheet)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n A L b t : ℕ}


def Retained [NeZero p] (A L t b : ℕ) (f : ZMod p → ℝ)
    (E : X p 3 → Prop) (ξ : X p 3 → ZMod p) (T : Point (ZMod p) → Prop) (S : Sheet p) : Prop :=
  (∀ x, T x → E (toSteps p x)) ∧ eps (L*t^b) ≤ Cube.pr T ∧
  (∀ x, T x → eps (A*t^b) ≤ freqMass f (toSteps p x) (ξ (toSteps p x))) ∧
  Separate3 T (representative ξ) ∧
  S.Bounded T (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) ∧
  S.Exact T (representative ξ) (L*t^b)

theorem selected_sheet (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ L n : ℕ, 1 ≤ L ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ} {E : X p 3 → Prop} {ξ : X p 3 → ZMod p},
      Arity.Selected 2 (A*t^b) f E ξ → ∃ T S, Retained A L t b f E ξ T S := by
  obtain ⟨L,n,hL,H⟩ := Response.arbitrary_sheet b hb A ha
  refine ⟨L,n,hL,fun t ht ht' => ?_⟩
  obtain ⟨M,hM⟩ := H t ht ht'
  refine ⟨M,?_⟩
  intro p _ hp f E ξ hs
  obtain ⟨he,hu⟩ := frequency_source hs
  obtain ⟨T,hT,hμ,hF,S,hS,hx⟩ := hM hp he hu
  exact ⟨T,S,hT,hμ,fun x hx' => hs.heavy _ (hT x hx'),hF,hS,hx⟩

theorem from_fifth (b : ℕ) (hb : 3 ≤ b) :
    ∃ L n : ℕ, 1 ≤ L ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
      ∃ E ξ, Arity.Selected 2 (Spectrum.cost 2*t^b) f E ξ ∧
        ∃ T S, Retained (Spectrum.cost 2) L t b f E ξ T S := by
  have hc : 1 ≤ Spectrum.cost 2 := by
    unfold Spectrum.cost
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨L,n,hL,H⟩ := selected_sheet b hb _ hc
  refine ⟨L,n,hL,fun t ht ht' => ?_⟩
  obtain ⟨M,hM⟩ := H t ht ht'
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hs⟩ := Arity.select 2 (Nat.one_le_pow b t (by omega)) hf hu
  exact ⟨E,ξ,hs,hM hp hs⟩

#print axioms selected_sheet
#print axioms from_fifth

end Cyclic.Orders.Joint.Height
end
