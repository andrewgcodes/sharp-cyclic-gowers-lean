import OrdersHistoricalRegistry

/-! The number of written endpoints and the word horizon are
absent from this choice of reference domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 800000 in
theorem setup (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {p m : ℕ} [Fact (Nat.Prime p)]
      {D : Point (ZMod p) → Prop} {R S T : ZMod p → ZMod p → V},
      eps (A*n) ≤ pr D →
      Separate (fstDom D) R → Separate (sndDom D) S → Separate (trdDom D) T →
      (∃ j ≤ A*n, ∃ u ≤ m, Chart j u (fstDom D) R) →
      (∃ j ≤ A*n, ∃ u ≤ m, Chart j u (sndDom D) S) →
      (∃ j ≤ A*n, ∃ u ≤ m, Chart j u (trdDom D) T) →
      Nonempty (ReferenceData (A*n) m (C*n) D R S T) := by
  obtain ⟨C,hC,H⟩ := reference_lifts (V:=V) A
  refine ⟨C,hC,?_⟩
  intro n hn p m _ D R S T hd hr hs ht h₁ h₂ h₃
  obtain ⟨M⟩ := measure_chart h₁
  obtain ⟨N⟩ := measure_chart h₂
  obtain ⟨L⟩ := measure_chart h₃
  obtain ⟨a,b,c,E,hE,hc,hx,hy,hz⟩ := H n hn D R S T hd hr hs ht
  obtain ⟨X⟩ := assemble_axis (f:=fun x => S x c) (g:=fun x => T x b) N.plane.hz L.plane.hz hx
  obtain ⟨Y⟩ := assemble_axis (f:=fun y => R y c) (g:=T a) M.plane.hz L.plane.hy hy
  obtain ⟨Z⟩ := assemble_axis (f:=R b) (g:=S a) M.plane.hy N.plane.hy hz
  obtain ⟨F,hF,hf,hX,hY,hZ⟩ := colors hE X.lifts Y.lifts Z.lifts
  exact ⟨⟨M,N,L,a,b,c,E,hc,X,Y,Z,F,hF,hX,hY,hZ,by
    exact (eps_le (by omega)).trans hf⟩⟩

#print axioms setup
end Cyclic.Orders.Joint.Response
end
