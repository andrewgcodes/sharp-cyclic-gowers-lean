import OrdersArityInputBounds

/-! Select the graph from the norm of the original
signal before supplying the comparison. Every admissible
short list and sparse comparison on that graph then gives
a bounded test on the entire derivative product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}
variable {n m : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop}
    {ξ : X p (d+1) → ZMod p}
open Cyclic.Orders.Flag.Removal (masked)
variable {I : Type}


def Starts (d n : ℕ) (F : ZMod p → ℝ)
    (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p) : Prop :=
  ∀ (A : ℕ) {I : Type} [Fintype I] (V : I → X p (d+1) → ZMod p → ℂ),
    (∀ i v, Bdd (V i v)) → ∀ a : X p (d+1) → I, Fintype.card I ≤ 2^(A*n^2) →
    ∀ (w : X p (d+1) → ℂ), Bdd w →
    ∀ (B : Fin (d+1) → X p (d+1) → ZMod p → ℂ), omitFactors B →
    2^(A*n+3) < p → ∀ S : X p (d+1) × ZMod p → Prop, eps (A*n) ≤ Cube.pr S →
    (∀ v t, S (v,t) → E v ∧
      ‖decorated w (chooseAt V a) B v t - chi (ξ v) t‖ ≤ eps (A*n+4)) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^(A*n+3) ∧ ∃ b c,
      Fintype.card (Word (d+1) → I) ≤ 2^((A*2^(d+1))*n^2) ∧
      (∀ i, Bdd (cornerList V j b c i)) ∧ Bdd (privateTest V a j b c) ∧
      eps (initialRate d A*n) ≤
        (𝔼 v, avg (fun x => (F x:ℂ)) v * conj (privateTest V a j b c v)).re

set_option maxHeartbeats 1400000 in
theorem initial_from_norm (d : ℕ) (hn : 1 ≤ n) (hf : Gowers.Glue.unit F)
    (hu : eps n ≤ Gowers.U (d+3) (fun x => (F x:ℂ))) :
    ∃ E ξ, Selected d (Spectrum.cost d*n) F E ξ ∧ Starts d n F E ξ := by
  obtain ⟨E,ξ,h⟩ := select d hn hf hu
  refine ⟨E,ξ,h,?_⟩
  intro A I _ V hv a hj w hw B hb hp S hs hc
  obtain ⟨j,hj₀,hj₁,b,c,hcard,hbdd,hgain⟩ := h.initial hf V hv a hj hw hb hp S hs hc
  rw [index_bound] at hcard
  exact ⟨j,hj₀,hj₁,b,c,hcard,hbdd,private_bdd V hv a j b c,
    (eps_le (initial_bound d A hn)).trans hgain⟩

#print axioms initial_from_norm

end Cyclic.Orders.Joint.Arity
end
