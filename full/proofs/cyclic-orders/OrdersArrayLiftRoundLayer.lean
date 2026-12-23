import OrdersArrayLiftIntegerConjugate

/-! Keep ordinary integral coefficients in the correction
at the chosen weight. The residual coefficients are still
bounded by one half. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}


lemma round_scalar {f : Sample m → ℝ} (hf : Depth 0 k f) :
    ∃ b : Sample m → ℝ, Depth 0 k b ∧
      (∃ R : MvPolynomial (Fin m) ℝ, IntegralPoly R ∧ ∀ z, eval z R = b z) ∧ Small k (fun z => f z + b z) := by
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
  · have hi : IntegralPoly (rounded Q) := fun t => ⟨_,rounded_coeff Q t⟩
    exact ⟨_,hi.neg,fun z => map_neg _ _⟩
  · rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le hd (by rw [totalDegree_neg]; exact hr))
  · intro z
    rw [map_sub,he,sub_eq_add_neg]

theorem round_layer (G : Model d) {X : Sample m → Vec d}
    (hx : Filtered G.w 0 X) (k : ℕ) :
    ∃ B : Sample m → Vec d, Filtered G.w 0 B ∧
      IntegerFamily B ∧
      (∀ z, G.level k (B z)) ∧
      ∀ a, G.w a = k → Small (G.w a) (fun z => X z a + B z a) := by
  choose b hb hi hs using fun a => round_scalar (hx a)
  let B := fun z a => if G.w a = k then b a z else 0
  refine ⟨B,?_,?_,?_,?_⟩
  · intro a
    by_cases h : G.w a = k
    · simpa only [B,if_pos h] using hb a
    simpa only [B,if_neg h] using (Depth.zero (m:=m) 0 (G.w a))
  · intro a
    by_cases h : G.w a = k
    · simpa only [B,if_pos h] using hi a
    exact ⟨_,IntegralPoly.const 0,fun z => by simp [B,h]⟩
  · exact fun _ _ ha => if_neg ha.ne
  intro a ha
  simpa only [B,if_pos ha] using hs a

#print axioms round_scalar
#print axioms round_layer

end Cyclic.Orders.Joint.ArrayLift
end
