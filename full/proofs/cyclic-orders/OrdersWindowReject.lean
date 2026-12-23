import OrdersWindowMoment

/-! Discard excessive empirical frequencies. Labels absent
in the population have zero mass in every sample, including samples
with repetitions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



variable {π : Z → I → X} {B : ℝ}

def overload (π : Z → I → X) (B : ℝ) (D : X → Prop) (z : Z) :=
  if B * pr D < mass π D z then mass π D z else 0

omit [Fintype Z] [Nonempty Z] in
lemma charge (π : Z → I → X) (B : ℝ) (D : X → Prop) (z : Z) :
    B * overload π B D z ≤ mass π D z ^ 2 / pr D := by
  have hx := (pr_range D).1
  have hm : 0 ≤ mass π D z := (pr_range _).1
  rcases hx.eq_or_lt with hz | hp
  · have hD : ∀ x, ¬D x := by
      intro x h
      have hi : 0 < pr D := by
        rw [Cube.pr_num]
        apply div_pos _ (Counting.size_pos _)
        rw [Counting.num_sum]
        exact sum_pos' (fun _ _ => by split <;> norm_num)
          ⟨x,mem_univ _,by simp [h]⟩
      exact (ne_of_lt hi) hz
    have he : mass π D z = 0 := by simp [mass,pr,Law.probability,hD]
    simp [overload,he]
  unfold overload
  split
  next h =>
    rw [le_div_iff₀ hp,sq,mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.le hm
  rw [mul_zero]
  exact div_nonneg (sq_nonneg _) hp.le

theorem Trial.charge (h : Trial π r) (hr : 0 ≤ r) (B : ℝ) (D : X → Prop) :
    B * (Law.unif Z).avg (overload π B D) ≤ pr D + r := by
  rw [← Law.avg_smul]
  apply ((Law.unif _).avg_mono (fun z _ => Window.charge π B D z)).trans
  simp only [div_eq_mul_inv,Law.avg_mul]
  have hd := (pr_range D).1
  apply (mul_le_mul_of_nonneg_right (h.moment D) (inv_nonneg.mpr hd)).trans
  rcases hd.eq_or_lt with he|he
  · simp [← he,hr]
  rw [← div_eq_mul_inv,div_le_iff₀ he]
  exact le_of_eq (by ring)

#print axioms Trial.charge
end Cyclic.Orders.Joint.Window
end
