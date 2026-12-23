import OrdersCrossingPublicInput

/-! Choose a single graph from the norm of the actual
signal before any comparisons are offered. A sparse
comparison then gives a signed test whose variation is
controlled entirely by the sampled public corners. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


def Swept (d n : ℕ) (F : ZMod p → ℝ)
    (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p) : Prop :=
  ∀ (A : ℕ) {I : Type} [Fintype I] (V : I → X p (d+1) → ZMod p → ℂ),
    (∀ i v, Bdd (V i v)) → ∀ a : X p (d+1) → I, Fintype.card I ≤ 2^(A*n^2) →
    ∀ (w : X p (d+1) → ℂ), Bdd w →
    ∀ (B : Fin (d+1) → X p (d+1) → ZMod p → ℂ), omitFactors B →
    2^(A*n+3) < p → sweepSize d A n ≤ p →
    ∀ S : X p (d+1) × ZMod p → Prop, eps (A*n) ≤ Cube.pr S →
    (∀ v t, S (v,t) → E v ∧
      ‖decorated w (chooseAt V a) B v t - chi (ξ v) t‖ ≤ eps (A*n+4)) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^(A*n+3) ∧ ∃ b c, PublicTest d A n F V j b c

set_option maxHeartbeats 1400000 in
theorem swept_of_initial (hf : Gowers.Glue.unit F) (h : Starts d n F E ξ) :
    Swept d n F E ξ := by
  intro A I _ V hv a hj w hw B hb hp hsize S hs hc
  obtain ⟨j,hj₀,hj₁,b,c,hcard,hbdd,_,hgain⟩ := h A V hv a hj w hw B hb hp S hs hc
  exact ⟨j,hj₀,hj₁,b,c,from_corners hf V a j b c hcard hbdd hsize hgain⟩

theorem sweep_from_norm (d : ℕ) (hn : 1 ≤ n) (hf : Gowers.Glue.unit F)
    (hu : eps n ≤ Gowers.U (d+3) (fun x => (F x:ℂ))) :
    ∃ E ξ, Selected d (Spectrum.cost d*n) F E ξ ∧ Swept d n F E ξ := by
  obtain ⟨E,ξ,h,hstart⟩ := initial_from_norm d hn hf hu
  exact ⟨E,ξ,h,swept_of_initial hf hstart⟩

#print axioms swept_of_initial
#print axioms sweep_from_norm

end Cyclic.Orders.Joint.Crossing
end
