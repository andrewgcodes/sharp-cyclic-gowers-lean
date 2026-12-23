import OrdersRectifyMode

/-! Correct the cocycle on every inner sum by evaluating the
three modal equalities at one suitable point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]

lemma simultaneous (P Q T : I → Prop) (h₁ : pr (fun i => ¬P i) ≤ 1/20)
    (h₂ : pr (fun i => ¬Q i) ≤ 1/20) (h₃ : pr (fun i => ¬T i) ≤ 1/20+1/100) :
    ∃ i, P i ∧ Q i ∧ T i := by
  apply Cube.pr_exists
  have he : pr (fun i => ¬ (P i ∧ Q i ∧ T i)) ≤ 1/20 + (1/20+(1/20+1/100)) := by
    refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
      (add_le_add h₁ ((Cube.union_bound _ _).trans (add_le_add h₂ h₃))))
    exact fun i hi => or_iff_not_imp_left.mpr fun hp =>
      or_iff_not_imp_left.mpr fun hq ht => hi ⟨of_not_not hp,of_not_not hq,ht⟩
  rw [Cube.pr_not] at he
  linarith

theorem exact_mode (v : I → X) (e : X → X → G) (S : X → Prop)
    (hs : ∀ x, S x → Shift v x)
    (h : pr (fun z : I × I => e (v z.1) (v z.2) ≠ 0) ≤ 1/100)
    (h₁ : ∀ x, S x → ∀ i j,
      e x (v i) + e (x+v i) (v j) = e x (v j) + e (x+v j) (v i))
    (h₂ : ∀ x y, S x → S y → S (x+y) → ∀ i,
      e x y + e (x+y) (v i) = e x (y+v i) + e y (v i)) :
    ∃ b : X → G, (∀ x, S x → pr (fun i => b x ≠ e x (v i)) ≤ 1/20) ∧
      ∀ x y, S x → S y → S (x+y) → e x y = b x+b y-b (x+y) := by
  have H (x) : ∃ g, S x → pr (fun i => g ≠ e x (v i)) ≤ 1/20 := by
    by_cases hx : S x
    · obtain ⟨i,hi⟩ := mode v (hs x hx) e h (h₁ x hx)
      exact ⟨e x (v i),fun _ => hi⟩
    exact ⟨0,fun he => (hx he).elim⟩
  choose b hb using H
  refine ⟨b,hb,?_⟩
  intro x y hx hy hxy
  have hm := (hs y hy (fun z => b x ≠ e x z)).trans (add_le_add (hb x hx) le_rfl)
  obtain ⟨i,hi,hj,hk⟩ := simultaneous (fun i => b y = e y (v i))
    (fun i => b (x+y) = e (x+y) (v i)) (fun i => b x = e x (y+v i))
    (hb y hy) (hb (x+y) hxy) hm
  exact eq_sub_iff_add_eq.mpr (by rw [hi,hj,hk];exact h₂ x y hx hy hxy i)

#print axioms exact_mode
end Cyclic.Orders.Joint.Rectify
end
