import OrdersCrossingVertexTable

/-! Observe the public vertex values at their two exact
arguments before raising to powers or multiplying. The
same dimensional budget applies after taking all corners. -/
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
variable {A C : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}


def OnVertices (d A C n : ℕ) (V : I → X p (d+1) → ZMod p → ℂ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2^(A*n+3) → ∀ b c (s : History p), s.length = d+1 →
    Shared (vertexTable V j b c) s
      (initialRate d A*n) (width d A n) (C*n^(d+1)) (C*n)

lemma vertex_price (hn : 1 ≤ n) :
    d+1+1+(A*n+3)+C*n ≤ (C+d+A+5)*n := by
  have hd := Nat.le_mul_of_pos_right d hn
  simp only [add_mul]
  omega

theorem OnVertices.corners (h : OnVertices d A C n V) (hn : 1 ≤ n)
    (hv : ∀ i v, Bdd (V i v)) :
    OnCorners d A (C+d+A+5) n V := by
  intro j hj hj' b c s hs
  exact (observe_vertices hv hj' (h j hj hj' b c s hs)).enlarge
    (Nat.mul_le_mul_right _ (by omega)) (vertex_price hn)

theorem Comparison.offer [Fintype I] (h : Comparison d A n E ξ V) (hn : 1 ≤ n)
    (hc : Fintype.card I ≤ 2^(A*n^2)) (hv : OnVertices d A C n V) :
    Offers d A (C+d+A+5) n E ξ :=
  ⟨I,inferInstance,V,hc,⟨h⟩,hv.corners hn h.unit⟩

#print axioms vertex_price
#print axioms OnVertices.corners
#print axioms Comparison.offer

end Cyclic.Orders.Joint.Crossing
end
