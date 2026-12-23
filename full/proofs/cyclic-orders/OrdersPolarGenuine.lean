import OrdersPolarGraph

/-! Obtain a graph for the original derivative
from the fifth-norm hypothesis. The measured inequality
uses the internal letters after the exact signed external
character has been removed. -/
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
open Polarize (outerWord outer_bounds outer_track)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem fifth_measured (A : ℕ) (ha : 1 ≤ A) :
    ∃ L C B n : ℕ, 1 ≤ L ∧ 1 ≤ C ∧ L+C ≤ B ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^labelExp) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
      Nonempty (MeasuredGraph f A B C L t) := by
  obtain ⟨L,C,B,n,hL,hC,hB,h⟩ := fifth_masked A ha
  refine ⟨L,C,B,n,hL,hC,hB,fun t ht hn => ?_⟩
  obtain ⟨M,hM⟩ := h t ht hn
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨_,_,_,D,_,_,_,S,hS,γ,U,m,hw,_,_,J,_,_,hG⟩ := hM hp hf hu
  obtain ⟨H,b,u,v,T,ζ,hT,he⟩ := hG
  refine ⟨⟨D,S,m,S.kernelAt γ U (L*t^labelExp+2),J,H,b,u,v,T,ζ,hS.bounded,hS.ordinary,hw,hT,
    fun x hx => (he x hx).1,fun x hx => (he x hx).2.1,?_⟩⟩
  intro x hx
  have hi : letters p b 0 = 1 := by simp only [letters,Fin.cons_zero]
  exact outer_track (S:=S) hi (S.openedAt H b) u v (commonSlope 3) x (he x hx).2.2

#print axioms fifth_measured

end Cyclic.Orders.Joint.Response
end
