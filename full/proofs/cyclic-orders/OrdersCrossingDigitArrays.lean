import OrdersCrossingDigits

/-! It suffices to read the whole box of short digits
on one orbit. All allowed offsets on the original long
axes then use this same orbit and the same metric bound. -/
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


def DigitArrays (d A C n : ℕ) (V : I → X p (d+1) → ZMod p → ℂ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2^(A*n+3) → ∀ {e : ℕ}, e ≤ digitRank d A*n → ∀ U : Fin e → ZMod p,
    ∀ {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ r ≤ C*n^(d+1), ∃ G : Nil.Model r, G.step = d+2 ∧ G.Realized ∧
      ∃ u, G.Linear N u ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow u i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^(C*n) * G.dist (G.orbit u x) (G.orbit u y) ∧
        ArrayBound V j U n
          (commonSlope (d+2)*blockIndex p t q.val x) (commonSlope (d+2)*blockIndex p t q.val y)
          |cutoff (x-t)| ((2:ℝ)^(C*n)*G.dist (G.orbit u x) (G.orbit u y))

theorem DigitArrays.uniform (h : DigitArrays d A C n V) (hn : 1 ≤ n) :
    UniformArrays d A C n V := by
  intro j hj hj' e he U N _ t q
  obtain ⟨r,hr,G,hk,hG,u,hu,hi,hL⟩ :=
    h j hj hj' (axis_rank A hn he) (expandBox n (axisCost d A*n) U) t q
  refine ⟨r,hr,G,hk,hG,u,hu,hi,?_⟩
  intro x y
  obtain ⟨hf,hv⟩ := hL x y
  exact ⟨hf,ArrayBound.of_digits hn hv⟩

theorem DigitArrays.offer [Fintype I] (h : DigitArrays d A C n V)
    (hn : 1 ≤ n) (hc : Fintype.card I ≤ 2^(A*n^2)) (hw : Comparison d A n E ξ V) :
    Offers d A (C+d+A+5) n E ξ :=
  (h.uniform hn).offer hn hc hw

#print axioms DigitArrays.uniform
#print axioms DigitArrays.offer

end Cyclic.Orders.Joint.Crossing
end
