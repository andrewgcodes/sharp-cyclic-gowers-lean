import OrdersWindowLaw

/-! For each label the diagonal contribution costs at
most its original probability times the exceptional pair fraction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



variable {π : Z → I → X}

theorem Trial.moment (h : Trial π r) (D : X → Prop) :
    (Law.unif Z).avg (fun z => mass π D z ^ 2) ≤ pr D ^ 2 + r * pr D := by
  obtain ⟨B,hB,h₂⟩ := h.two
  let P := fun (z : Z) (y : I × I) => D (π z y.1) ∧ D (π z y.2)
  have he : (fun z => mass π D z ^ 2) = fun z => pr (P z) := by
    funext z
    exact (square (D ∘ π z)).symm
  rw [he,← pr_pair P,pr_pair_rev P]
  have ht (y : I × I) : pr (fun z => P z y) ≤
      pr D ^ 2 + (if B y then (1:ℝ) else 0) * pr D := by
    rcases y with ⟨i,j⟩
    split
    · rw [one_mul]
      exact (pr_mono (Q:=fun z => D (π z i)) fun z hz => hz.1).trans
        ((h.one D i).le.trans (le_add_of_nonneg_left (sq_nonneg _)))
    next hy =>
      rw [zero_mul,add_zero]
      exact (h₂ D i j hy).le
  apply ((Law.unif _).avg_mono (fun y _ => ht y)).trans
  rw [Law.avg_add,Law.avg_const,Law.avg_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (pr_range D).1)

#print axioms Trial.moment
end Cyclic.Orders.Joint.Window
end
