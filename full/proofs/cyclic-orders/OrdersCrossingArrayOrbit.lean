import OrdersCrossingArrayCalls

/-! A common orbit for a bounded number of generators
suffices. It can depend on the generators and harmonic,
and must work simultaneously for the offsets, masks and
public entries in the corresponding box. -/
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


def UniformArrays (d A C n : ℕ) (V : I → X p (d+1) → ZMod p → ℂ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2^(A*n+3) → ∀ {e : ℕ}, e ≤ 9*d+11 → ∀ U : Fin e → ZMod p,
    ∀ {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ r ≤ C*n^(d+1), ∃ G : Nil.Model r, G.step = d+2 ∧ G.Realized ∧
      ∃ u, G.Linear N u ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow u i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^(C*n) * G.dist (G.orbit u x) (G.orbit u y) ∧
        ArrayBound V j U (arrayBits d A n)
          (commonSlope (d+2)*blockIndex p t q.val x) (commonSlope (d+2)*blockIndex p t q.val y)
          |cutoff (x-t)| ((2:ℝ)^(C*n)*G.dist (G.orbit u x) (G.orbit u y))

theorem UniformArrays.vertices (h : UniformArrays d A C n V) (hn : 1 ≤ n) :
    OnVertices d A C n V := by
  intro j hj hj' z c s hs a b N _ t q
  obtain ⟨e,he,U,hgen,ha,hc,hz⟩ := common_generators hs (fun i => a i+b) c z
  obtain ⟨r,hr,G,hk,hG,u,hu,hi,hL⟩ := h j hj hj' he U t q
  refine ⟨r,hr,G,hk,hG,u,hu,hi,?_⟩
  intro x y
  obtain ⟨hf,hv⟩ := hL x y
  exact ⟨hf,hv.calls (a:=a) (b:=b) hn hs hgen ha hc hz⟩

theorem UniformArrays.offer [Fintype I] (h : UniformArrays d A C n V)
    (hn : 1 ≤ n) (hc : Fintype.card I ≤ 2^(A*n^2)) (hw : Comparison d A n E ξ V) :
    Offers d A (C+d+A+5) n E ξ :=
  hw.offer hn hc (h.vertices hn)

#print axioms UniformArrays.vertices
#print axioms UniformArrays.offer

end Cyclic.Orders.Joint.Crossing
end
