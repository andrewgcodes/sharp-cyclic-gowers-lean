import OrdersCatalogueCover

/-! The origin of a fixed progression hits a dense set at
two different indices with positive probability, even if some
of the entries coincide. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [Nonempty I] {B J : ℕ} {δ : ℝ}
variable [AddCommGroup H]

def hits (P : H → Prop) (f : Fin (B+1) → H) (x : H) :=
  ∃ i j, i < j ∧ P (x+f i) ∧ P (x+f j)

def rate (B : ℕ) : ℝ := 1/(B+1)

omit [Fintype H] in
theorem sparse {P : H → Prop} {f : Fin (B+1) → H} {x : H} (h : ¬ hits P f x) :
    pr (fun i => P (x+f i)) ≤ rate B := by
  rw [Cube.pr_num,Counting.size,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold Counting.num
  rw [Nat.cast_le_one]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hx := (mem_filter.mp hi).2
  have hy := (mem_filter.mp hj).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact h ⟨i,j,h',hx,hy⟩
  exact h ⟨j,i,h',hy,hx⟩

theorem frequent (P : H → Prop) (f : Fin (B+1) → H) (h : 2*rate B ≤ pr P) :
    rate B ≤ pr (hits P f) := by
  let A := fun x i => P (x+f i)
  have he (i) : pr (fun x => A x i) = pr P := Cube.pr_equiv (Equiv.addRight (f i)) P
  have hm : (Law.unif H).avg (fun x => pr (A x)) = pr P := by
    rw [← Cube.pr_pair A,Cube.pr_pair_rev A]
    simp_rw [he]
    rw [Law.avg_const]
  have hu : pr P ≤ pr (hits P f) + rate B := by
    rw [← hm,pr,Law.probability,← (Law.unif H).avg_const (rate B),← Law.avg_add]
    refine Law.avg_mono _ fun x _ => ?_
    split
    · exact (Cube.pr_range _).2.trans (le_add_of_nonneg_right (by unfold rate;positivity))
    rename_i hx
    rw [zero_add]
    exact sparse hx
  linarith only [h,hu]

#print axioms frequent
end Cyclic.Orders.Joint.Catalogue
end
