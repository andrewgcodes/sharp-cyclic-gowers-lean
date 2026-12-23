import OrdersPolarActual

/-! Apply the marked diagonal transfer to the actual
fifth-norm input. Both the initial triple graph and the new
one for the same function are retained. -/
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
open Reclose (Retraction enlarged insertTop)
open NearFour.Exact (Tracks)
open NearFour.Exact.Periods (dot)
open Polarize (letters opened external opening)
variable {S} {A B t m : ℕ} {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {ω : Fin m → Vec (S.q+S.width)}
    {ξ : Point (ZMod p) → ZMod p}
open Tall (labelExp wordExp)
open Gowers
open Gowers.Glue (unit)
open Cyclic.Orders.Flag (phase der X)
open Polarize (active withClock diagonalCost transfer_triple)
variable [Tall.Scale] {C L : ℕ}


set_option maxHeartbeats 5200000 in
theorem fifth_masked (A : ℕ) (ha : 1 ≤ A) :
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
          S.Fractional (S.kernelAt γ U (L*t^labelExp+2)) J B t T ∧
    (let j := measurementCost A B C L*t^labelExp
    ∃ (H : S.Expansions (S.kernelAt γ U (L*t^labelExp+2)) J B t T) (b : Vec (S.q+S.width+m)) (u : X p 3)
      (v : Fin (copiesDiag 3) → ZMod p) (T' : X p 3 → Prop) (ζ : X p 3 → ZMod p),
    eps (diagonalCost 3*j) ≤ pr T' ∧ ∀ x, T' x →
      active (T ∘ (toSteps p).symm) u v (commonSlope 3) x ∧
      eps (diagonalCost 3*j) ≤ ‖hat (der (fun y => (f y:ℂ)) x) (ζ x)‖ ∧
      Tracks (letters p b) (0 : Fin 0 → ZMod p) (2^(diagonalCost 3*j))
        (phase (fun z => withClock 0 (S.openedAt H b ((toSteps p).symm z))
          (S.outside ((toSteps p).symm z))) u v (commonSlope 3) x) (ζ x)) := by
  obtain ⟨L,C,B,n,hL,hC,hB,h⟩ := fifth_fractional A ha
  refine ⟨L,C,B,n,hL,hC,hB,fun t ht hn => ?_⟩
  obtain ⟨M,hM⟩ := h t ht hn
  refine ⟨max M 4,?_⟩
  intro p _ hp f hf hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  obtain ⟨E,ξ,hE,T,hT,hd,hsep,S,hS,γ,U,m,hw,ω,hp',J,hJ,hF⟩ := hM h₁ hf hu
  refine ⟨E,ξ,hE,T,hT,hd,hsep,S,hS,γ,U,m,hw,ω,hp',J,hJ,hF,?_⟩
  exact hF.transfer (by omega) ht hf hE hT hd hS.bounded hw hJ

#print axioms fifth_masked

end Cyclic.Orders.Joint.Response
end
