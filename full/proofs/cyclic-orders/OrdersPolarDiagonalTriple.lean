import OrdersPolarRecover

/-! Combine the mask, external clock term and
fourth-mass inequality directly on the selected triples.
All translated corners remain on the given restriction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open Response (Point toSteps)
variable {n : ℕ}


variable [Fact (Nat.Prime p)] {f : ZMod p → ℝ}
  {E : X p 3 → Prop} {ξ : X p 3 → ZMod p} {D : Point (ZMod p) → Prop}

theorem transfer_triple (hp : 3 < p) (hj : 2 ≤ j) (hm : m+d ≤ 2^j)
    (hf : Bdd (fun x => (f x:ℂ))) (h : Triple n f E ξ)
    (hD : ∀ z, D z → E (toSteps p z)) (hd : eps j ≤ Cube.pr D) (hn : n*2 ≤ j)
    {i : Fin m} (hi : γ i = 1)
    (V : Point (ZMod p) → Vec m →ₗ[ℝ] ℝ) (κ : Point (ZMod p) → ZMod p)
    (ht : ∀ z, D z → Tracks γ χ (2^j) (V z) (ξ (toSteps p z) - κ z)) :
    ∃ (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p) (T : X p 3 → Prop) (η : X p 3 → ZMod p),
      eps (diagonalCost 3*j) ≤ Cube.pr T ∧ ∀ x, T x →
        active (D ∘ (toSteps p).symm) a b (commonSlope 3) x ∧
        eps (diagonalCost 3*j) ≤ ‖hat (der (fun x => (f x:ℂ)) x) (η x)‖ ∧
        Tracks γ χ (2^(diagonalCost 3*j))
          (phase (fun z => withClock i (V ((toSteps p).symm z)) (κ ((toSteps p).symm z)))
            a b (commonSlope 3) x) (η x) := by
  have hs := mark_triple h hD hd hn hi V κ ht
  obtain ⟨a,b,hb⟩ := transfer_marked (by decide : 0 < 3) hp hj hm hf _ _ hs
  have hc : 1 ≤ diagonalCost 3*j := Nat.mul_pos (by unfold diagonalCost;omega) (by omega)
  exact ⟨a,b,recover_marked hf hc hb⟩

#print axioms transfer_triple

end Cyclic.Orders.Joint.Polarize
end
