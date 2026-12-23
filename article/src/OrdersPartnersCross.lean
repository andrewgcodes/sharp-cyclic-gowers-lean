import OrdersPartnersCrossCube
import SharpNetworkGCS
import SharpGowersTwist

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false

variable {s : ℕ} {M : Twist.IMat s} {B : Vec s → Vec s → ℝ}
variable {θ : Z s → ℂ} {g h : Vec s → ℂ}

namespace Cross

/-- For common lattice phase, reflection bounds a mixed average by the
larger of the two diagonal averages. -/
theorem diagonal (hg : Twist.Conditions M B θ g) (hh : Twist.Conditions M B θ h) :
    ‖Twist.mixedMean (faces g h)‖ ≤ max ‖Twist.cubeMean g‖ ‖Twist.cubeMean h‖ := by
  have hall (w : Twist.Corner) : Twist.Conditions M B θ (faces g h w) := by
    rw [faces]; split <;> assumption
  have ha : Twist.Affine (fun _ => θ) := fun _ _ _ _ _ => rfl
  have hp := Twist.mixed_CS_pow (F := faces g h) (θ := fun _ => θ) hall ha
  apply (pow_le_pow_iff_left₀ (norm_nonneg _)
    (le_max_of_le_left (norm_nonneg _)) (by decide : (8:ℕ) ≠ 0)).mp
  refine hp.trans ?_
  let z := max ‖Twist.cubeMean g‖ ‖Twist.cubeMean h‖
  calc
    _ ≤ ∏ _ : Twist.Corner, z := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro w _
      rw [faces]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_finset,Fintype.card_fin]
      rfl

lemma normSq_le (hb : ∀ x, ‖g x‖ ≤ 1) : Twist.normSq g ≤ 1 := by
  unfold Twist.normSq
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (1:ℝ))
    (ae_of_all _ fun _ => pow_le_one₀ (norm_nonneg _) (hb _))).trans_eq ?_
  simp

end Cross

/-- A large integrated Fourier fourth moment for two possibly distinct
sections bounds the rank of their alternating form. -/
theorem cross_rank :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {s n : ℕ} {M : Twist.IMat s} {B : Vec s → Vec s → ℝ}
      {θ : Z s → ℂ} {g h : Vec s → ℂ},
      2 ≤ n → Twist.Conditions M B θ g → Twist.Conditions M B θ h →
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      eps n ≤ (∫ w, ∑' l, ‖mFourierCoeff (cross B g h w) l‖^4 ∂haar s) →
      M.rank ≤ C*n := by
  obtain ⟨C,hC⟩ := Twist.rank_bound
  refine ⟨C+1,by omega,?_⟩
  intro s n M B θ g h hn hg hh hu hv hl
  have hc := Cross.diagonal hg hh
  rw [Cross.mixed_integral hg hh hu hv,Complex.norm_real,Real.norm_eq_abs] at hc
  have hm := (hl.trans (le_abs_self _)).trans hc
  apply le_trans _ (Nat.mul_le_mul_right n (Nat.le_succ C))
  rcases le_max_iff.mp hm with h₁|h₂
  · exact hC hn hg (Cross.normSq_le hu) h₁
  · exact hC hn hh (Cross.normSq_le hv) h₂

#print axioms Cross.diagonal
#print axioms cross_rank

end Cyclic.Orders.Nil
end
