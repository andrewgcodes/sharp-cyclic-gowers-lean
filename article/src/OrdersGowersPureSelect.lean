import OrdersGowersPureJensen

/-! Choose one base and one coset, preserving the entire fourth moment
lower bound. The translate is selected after the base has been fixed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}

open Toral

theorem coset_select {i : Torus s →+ Torus d} (hi : Measurable i) {g : Torus d → ℝ}
    (hg : Measurable g) (hb : ∀ a, ‖g a‖ ≤ 1) :
    ∃ a₀, (∫ a, g a ∂haar d) ≤ ∫ w, g (a₀ + i w) ∂haar s := by
  let F := fun a w => g (a+i w)
  have hm : Measurable (Function.uncurry F) := hg.comp (measurable_fst.add (hi.comp measurable_snd))
  have hI : Integrable (Function.uncurry F) ((haar d).prod (haar s)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => hb _)
  have he : (∫ a, ∫ w, F a w ∂haar s ∂haar d) = ∫ a, g a ∂haar d := by
    rw [integral_integral_swap hI]
    simp only [F,integral_add_right_eq_self g,integral_const,probReal_univ,one_smul]
  rw [← he]
  exact exists_integral_le hI.integral_prod_left

theorem select {G : Torus d → Torus d → ℂ} {i : Torus s →+ Torus d}
    (hi : Measurable i) (hg : Measurable (Function.uncurry G)) (hb : ∀ a x, ‖G a x‖ ≤ 1) :
    ∃ a₀ x, (∫ a, ∑' l, power (haar d) i (G a) l ^ 2 ∂haar d) ≤
      ∫ w, fourth (slice i (G (a₀+i w)) x) ∂haar s := by
  let D := fun a x => fourth (slice i (G a) x)
  have hm : Measurable (Function.uncurry D) := fourth_measurable hi hg
  have hd (a x) : ‖D a x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (fourth_nonneg _)]
    exact fourth_le (measurable_slice hi (hg.of_uncurry_left (x := a)) x) (fun _ => hb _ _)
  have hI : Integrable (Function.uncurry D) ((haar d).prod (haar d)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => hd _ _)
  have he : (∫ a, ∑' l, power (haar d) i (G a) l ^ 2 ∂haar d) ≤
      ∫ a, ∫ x, D a x ∂haar d ∂haar d :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _)
      hI.integral_prod_left (Eventually.of_forall fun a => jensen hi hg.of_uncurry_left (hb a))
  rw [integral_integral_swap hI] at he
  obtain ⟨x,hx⟩ := exists_integral_le hI.integral_prod_right
  obtain ⟨a₀,ha⟩ := coset_select hi (g := fun a => D a x) hm.of_uncurry_right (fun a => hd a x)
  exact ⟨a₀,x,he.trans (hx.trans ha)⟩

#print axioms select

end Cyclic.Orders.Nil.Pure
end
