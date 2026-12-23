import OrdersCrossingVertexLines

/-! All sampling choices for one history use the same
small list of generators. Translate the initial diagonal
before following the calls and the corner masks. -/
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
open NearFour (blockIndex)
variable {A C e : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}
variable {s : History p} {U : Fin e → ZMod p} {j : ℕ}


def arrayBits (d A n : ℕ) := publicRate d A*n^2 + 3*(d+1) + 1

theorem ArrayBound.calls (hn : 1 ≤ n) (hs : s.length = d+1)
    {a : X p (d+2)} {c : X p (d+1)} {z b x y : ZMod p} {ρ R : ℝ}
    (h : ArrayBound V j U (arrayBits d A n) x y ρ R)
    (hgen : ∀ u ∈ generators s, u ∈ Set.range U)
    (ha : ∀ i, a i+b ∈ Set.range U) (hc : ∀ i, c i ∈ Set.range U) (hz : z ∈ Set.range U) :
    pullCalls s (initialRate d A*n) (width d A n)
      (fun v w => ∀ i, ρ * ‖vertexTable V j z c v i - vertexTable V j z c w i‖ ≤ R)
      (fun i => a i+(x+b)) (fun i => a i+(y+b)) := by
  have ht : requiredSize s.length (initialRate d A*n) (width d A n) ≤
      2^(publicRate d A*n^2) := by
    rw [hs]
    exact (public_scale d A hn).2.2
  rw [show (fun i => a i+(x+b)) = (fun i => (a i+b)+x) by funext i; abel,
    show (fun i => a i+(y+b)) = (fun i => (a i+b)+y) by funext i; abel]
  refine pull_diagonal (a:=fun i => a i+b) s hgen ht ha ?_
  intro v w hv
  rw [hs] at hv
  exact h.vertex hc hz hv

#print axioms ArrayBound.calls

end Cyclic.Orders.Joint.Crossing
end
