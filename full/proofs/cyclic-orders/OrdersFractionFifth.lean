import OrdersFractionThree

/-! A single heavy triple restriction for the actual
fifth-norm input carries all three fractional certificates.
The original coarse table and the reclosed real readout
are retained. -/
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


open Gowers
open Gowers.Glue (unit)

omit [Tall.Scale] in
theorem Sheet.Projected.restrict [Fact (Nat.Prime p)] (h : S.Projected γ U w D) (he : ∀ x, E x → D x) :
    S.Projected γ U w E := by
  intro i V _ L hl
  exact Fraction.restrict_pair (h i L hl) (shadow_mono he i)

set_option maxHeartbeats 4200000 in
theorem fifth_fractional (A : ℕ) (ha : 1 ≤ A) :
    ∃ L C B n : ℕ, 1 ≤ L ∧ 1 ≤ C ∧ L+C ≤ B ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^labelExp) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^labelExp)) f E ξ ∧
    ∃ T : Point (ZMod p) → Prop, (∀ x, T x → E (toSteps p x)) ∧ eps (B*t^labelExp) ≤ pr T ∧
      Separate3 T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) ∧
      ∃ S : Sheet p, S.Prepared T (fun z => ((ξ (toSteps p z)).val:ℝ)/p)
        (L*t^labelExp) (L*t^wordExp) (L*t^(2*labelExp+2)) (L*t^(3*labelExp)) ∧
      ∃ γ U m, S.q+S.width+m ≤ C*t^(2*labelExp+2) ∧
      ∃ ω : Fin m → Vec (S.q+S.width), S.Projected γ U (L*t^labelExp+2) T ∧
        ∃ J : ∀ i, Retraction (S.kernelAt γ U (L*t^labelExp+2) i),
          S.Reclosed ω (S.kernelAt γ U (L*t^labelExp+2)) J T
            (fun z => ((ξ (toSteps p z)).val:ℝ)/p) (2^(C*t^labelExp)) ∧
          S.Fractional (S.kernelAt γ U (L*t^labelExp+2)) J B t T := by
  obtain ⟨L,C,n,hL,hC,h⟩ := fifth_reclosed labelExp (by have := Tall.label_lower;omega) A ha
  obtain ⟨B,hB,hf⟩ := fraction_three (L+C) (by omega)
  refine ⟨L,C,B,n,hL,hC,hB,fun t ht hn => ?_⟩
  obtain ⟨M,hM⟩ := h t ht hn
  obtain ⟨N,hN⟩ := hf t ht
  refine ⟨max M N,?_⟩
  intro p _ hp f hu hv
  obtain ⟨hp₁,hp₂⟩ := max_le_iff.mp hp
  obtain ⟨E,ξ,hE,D,hD,hd,hs,S,hS,γ,U,m,hm,ω,hp',J,hJ⟩ := hM hp₁ hu hv
  have hb := hS.bounded.mono (Nat.mul_le_mul_right _ (Nat.le_add_right L C))
    (Nat.mul_le_mul_right _ (Nat.le_add_right L C)) le_rfl le_rfl
  obtain ⟨T,hT,ht',hF⟩ := hN hp₂ J hb
    ((eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left C L))).trans hd) hp'
  exact ⟨E,ξ,hE,T,fun x hx => hD _ (hT x hx),ht',hs.restrict hT,S,hS.restrict hT,
    γ,U,m,hm,ω,hp'.restrict hT,J,(fun x hx => hJ x (hT x hx)),hF⟩

#print axioms Sheet.Projected.restrict
#print axioms fifth_fractional

end Cyclic.Orders.Joint.Response
end
