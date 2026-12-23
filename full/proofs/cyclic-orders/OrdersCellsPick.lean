import OrdersCellsSquare

/-! The reference for a class is fixed across all rows.
The two points need only occur together on a row being retained. -/
noncomputable section
namespace Cyclic.Orders.Joint.Cells
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I H K : Type} [Fintype I] [Nonempty I] {δ α : ℝ}
    {P : H → I → Prop} {Q : H → H → I → Prop}

def retained (P : H → I → Prop) (Q : H → H → I → Prop) (x y : H) :=
  pr (fun i => P x i ∧ P y i ∧ Q x y i)

lemma deduct (x y : H) (h : pr (fun i => (P x i ∧ P y i) ∧ ¬ Q x y i) ≤ δ) :
    overlap P x y ≤ retained P Q x y + δ := by
  apply le_trans _ ((Cube.union_bound _ _).trans (add_le_add le_rfl h))
  apply Cube.pr_mono
  rintro i ⟨hx,hy⟩
  by_cases he : Q x y i
  · exact .inl ⟨hx,hy,he⟩
  exact .inr ⟨⟨hx,hy⟩,he⟩

theorem pick (s : Finset H) (hs : s.Nonempty) (α : ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, pr (fun i => (P x i ∧ P y i) ∧ ¬ Q x y i) ≤ δ) :
    ∃ y ∈ s, (∑ x ∈ s, (2*α*pr (P x) - (α^2+δ))) ≤
      ∑ x ∈ s, retained P Q x y := by
  obtain ⟨y,hy,hm⟩ := exists_max_image s (fun y => ∑ x ∈ s, retained P Q x y) hs
  refine ⟨y,hy,?_⟩
  have H (z) (hz : z ∈ s) : ∑ x ∈ s, overlap P x z ≤
      (∑ x ∈ s, retained P Q x y) + s.card * δ := by
    apply (sum_le_sum (s:=s) (fun x hx => deduct x z (h x hx z hz))).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (hm z hz) le_rfl
  have ht := (tangent P s α).trans (add_le_add (sum_le_sum H) le_rfl)
  rw [sum_const,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hs) : 0 < (s.card:ℝ))
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [ht]

#print axioms pick
end Cyclic.Orders.Joint.Cells
end
