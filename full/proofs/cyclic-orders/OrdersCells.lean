import OrdersCellsPick

/-! Conditional Cauchy–Schwarz, allowing exceptions for every
fixed pair of endpoints. No dependence on the number of cells. -/
noncomputable section
namespace Cyclic.Orders.Joint.Cells
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I H K : Type} [Fintype I] [Nonempty I] {δ α : ℝ}
    {P : H → I → Prop} {Q : H → H → I → Prop}
variable [Fintype H] [Nonempty H]

lemma combine (tag : H → K) (α : ℝ) (h : ∀ x y, tag x = tag y →
    pr (fun i => (P x i ∧ P y i) ∧ ¬ Q x y i) ≤ δ) :
    ∃ r : K → H, (∀ x, tag (r (tag x)) = tag x) ∧
      (∑ x, (2*α*pr (P x)-(α^2+δ))) ≤ ∑ x, retained P Q x (r (tag x)) := by
  let S := Cube.values tag
  let T := fun b => univ.filter fun x => tag x = b
  have ht (x) : tag x ∈ S := mem_image_of_mem tag (mem_univ _)
  have hs (b) (hb : b ∈ S) : (T b).Nonempty := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hb
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  choose! r hr ha using fun b hb => pick (T b) (hs b hb) α
    (fun x hx y hy => h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  refine ⟨r,fun x => (mem_filter.mp (hr _ (ht x))).2,?_⟩
  rw [← sum_fiberwise_of_maps_to (fun x _ => ht x) (fun x => 2*α*pr (P x)-(α^2+δ)),
    ← sum_fiberwise_of_maps_to (fun x _ => ht x) (fun x => retained P Q x (r (tag x)))]
  apply sum_le_sum
  intro b hb
  refine (ha b hb).trans_eq (sum_congr rfl (fun x hx => ?_))
  rw [(mem_filter.mp hx).2]

theorem reference (tag : H → K) (h : ∀ x y, tag x = tag y →
    pr (fun i => (P x i ∧ P y i) ∧ ¬ Q x y i) ≤ δ)
    (hα : 0 ≤ α) (hp : α ≤ pr (fun z : H × I => P z.1 z.2)) :
    ∃ r : K → H, (∀ x, tag (r (tag x)) = tag x) ∧
      α^2-δ ≤ pr (fun z : H × I => P z.1 z.2 ∧ P (r (tag z.1)) z.2 ∧
        Q z.1 (r (tag z.1)) z.2) := by
  obtain ⟨r,hr,hb⟩ := combine tag α h
  refine ⟨r,hr,?_⟩
  rw [Cube.pr_pair P] at hp
  rw [Cube.pr_pair (fun x i => P x i ∧ P (r (tag x)) i ∧ Q x (r (tag x)) i)]
  have ha : (Law.unif H).avg (fun x => 2*α*pr (P x)-(α^2+δ)) ≤
      (Law.unif H).avg (fun x => retained P Q x (r (tag x))) := by
    simp only [Law.avg,Law.unif,← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  rw [Law.avg_sub,Law.avg_smul,Law.avg_const] at ha
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hp hα]) ha

#print axioms reference
end Cyclic.Orders.Joint.Cells
end
