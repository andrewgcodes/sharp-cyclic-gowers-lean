import OrdersArrayLiftRound
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Subtract an integer polynomial at the current
weight. All lower coordinates stay fixed, and the
correction is integral at every integer argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ}


def Small (k : ℕ) (f : Sample m → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ k ∧
    (∀ t, |coeff t P| ≤ 1/2) ∧ ∀ z, eval z P = f z

lemma adjust_scalar {f : Sample m → ℝ} (hf : Depth 0 k f) :
    ∃ b : Sample m → ℝ, Depth 0 k b ∧
      (∀ z, Nil.integral z → Whole (b z)) ∧ Small k (fun z => f z + b z) := by
  obtain ⟨Q,hQ,he⟩ := hf
  have hd : Q.totalDegree ≤ k := by
    rcases hQ with rfl|h
    · simp
    · omega
  have hr := (rounded_degree Q).trans hd
  refine ⟨fun z => -eval z (rounded Q),?_,?_,Q-rounded Q,?_,rounded_small Q,?_⟩
  · refine ⟨-rounded Q,Or.inr ?_,fun z => map_neg _ _⟩
    rw [totalDegree_neg,Nat.add_zero]
    exact hr
  · intro z hz
    obtain ⟨n,hn⟩ := rounded_integral hz Q
    exact ⟨-n,(congrArg Neg.neg hn).trans (Int.cast_neg n).symm⟩
  · rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le hd (by rw [totalDegree_neg]; exact hr))
  · intro z
    rw [map_sub,he,sub_eq_add_neg]

theorem adjust_layer (G : Model d) {X : Sample m → Vec d}
    (hx : Filtered G.w 0 X) (k : ℕ) :
    ∃ B : Sample m → Vec d, Filtered G.w 0 B ∧
      (∀ z, Nil.integral z → Nil.integral (B z)) ∧
      (∀ z, G.level k (B z)) ∧
      ∀ a, G.w a = k → Small (G.w a) (fun z => X z a + B z a) := by
  choose b hb hi hs using fun a => adjust_scalar (hx a)
  let B := fun z a => if G.w a = k then b a z else 0
  refine ⟨B,?_,?_,?_,?_⟩
  · intro a
    by_cases h : G.w a = k
    · simpa only [B,if_pos h] using hb a
    simpa only [B,if_neg h] using (Depth.zero (m:=m) 0 (G.w a))
  · intro z hz a
    by_cases h : G.w a = k
    · rw [show B z a = b a z from if_pos h]
      exact hi a z hz
    exact ⟨0,by simp [B,h]⟩
  · exact fun _ _ ha => if_neg ha.ne
  intro a ha
  simpa only [B,if_pos ha] using hs a

#print axioms adjust_scalar
#print axioms adjust_layer

end Cyclic.Orders.Joint.ArrayLift
end
