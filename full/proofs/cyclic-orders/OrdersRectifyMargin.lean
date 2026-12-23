import OrdersRectifyUniform

/-! Control the translated mass on an integer box at a chosen
polynomial precision. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
variable {I : Type} [Fintype I]

theorem margin (H N : I → ℕ) (B : ℕ)
    (hN : ∀ i, 2*(B+1)*Fintype.card I*N i ≤ H i) :
    pr (fun y => ¬Core H N y) ≤ 1/(B+1) := by
  let d := Fintype.card I
  by_cases hd : d = 0
  · have h : IsEmpty I := Fintype.card_eq_zero_iff.mp hd
    have hh (y) : Core H N y := fun i => isEmptyElim i
    simp only [hh,not_true_eq_false,pr,Law.probability,↓reduceIte,Law.avg_const]
    positivity
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h (i : I) : pr (fun y : Sample H => boundary (H i) (N i) (y i)) ≤
      1/((B+1)*(d:ℝ)) := by
    rw [sample_fraction]
    apply boundary_le.trans
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : 2*((B:ℝ)+1)*(d:ℝ)*N i ≤ H i := by exact_mod_cast hN i
    linarith only [hc]
  apply le_trans _ ((Cube.pr_union_bound h).trans ?_)
  · exact Cube.pr_mono (fun y hy => by simpa only [Core,not_forall,not_not] using hy)
  change (d:ℝ)*(1/((B+1)*d)) ≤ (1:ℝ)/(B+1)
  exact le_of_eq (by field_simp)

theorem translated (H N : I → ℕ) (B : ℕ) (hN : ∀ i, 2*(B+1)*Fintype.card I*N i ≤ H i)
    {x : I → ℤ} (hx : Within N x) : ∀ P : (I → ℤ) → Prop, pr (fun y : Sample H => P (x+base y)) ≤
      pr (fun y : Sample H => P (base y)) + 1/(B+1) := by
  choose! f hf using inside H N hx
  intro P
  have h : pr (fun y : Sample H => P (x+base y) ∧ Core H N y) ≤
      pr (fun y : Sample H => P (base y)) := by
    rw [Cube.pr_num,Cube.pr_num]
    apply div_le_div_of_nonneg_right _ (Counting.size_nonneg _)
    apply Counting.num_inj f
    · intro y hy
      rw [hf y hy.2]
      exact hy.1
    intro y z hy hz he
    apply base_inj H
    exact add_left_cancel ((hf y hy.2).symm.trans ((congrArg base he).trans (hf z hz.2)))
  apply le_trans _ ((Cube.union_bound _ _).trans (add_le_add h (margin H N B hN)))
  exact Cube.pr_mono (fun y hy => or_iff_not_imp_right.mpr fun hh => ⟨hy,of_not_not hh⟩)

#print axioms translated
end Cyclic.Orders.Joint.Rectify
end
