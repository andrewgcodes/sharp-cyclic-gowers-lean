import OrdersTorusDefs

/-! Increasing the order by one prefixes a direction. The same
operation preserves cube-test identities, also at order zero. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}


def more (F : Args J X → X → ℂ) (a : Args (J+1) X) :=
  Gowers.delta (a 0) (F (Fin.tail a))

omit [MeasurableSpace X] in
lemma more_cons (F : Args J X → X → ℂ) (u : X) (a : Args J X) :
    more F (Fin.cons u a) = Gowers.delta u (F a) := by
  rw [more,Fin.cons_zero,Fin.tail_cons]

omit [MeasurableSpace X] in
lemma derivs_zero (f : X → ℂ) (a : Args 0 X) : derivs f a = f :=
  funext (Gowers.cube_zero f a)

omit [MeasurableSpace X] in
lemma derivs_succ (J : ℕ) (f : X → ℂ) :
    (derivs f : Args (J+1) X → X → ℂ) = more (derivs f) := by
  funext a x
  change Gowers.cube _ a x = _
  conv_lhs => rw [← Fin.cons_self_tail a]
  exact Gowers.cube_cons f _ _ _

omit [MeasurableSpace X] in
lemma delta_derivs (f : X → ℂ) (a : Args J X) (y x : X) :
    Gowers.delta y (derivs f a) x = derivs (Gowers.delta y f) a x :=
  (Gowers.cube_cons f a y x).symm.trans (Gowers.cube_delta f a y x).symm

omit [MeasurableSpace X] in
lemma delta_unit (hb : ∀ x, ‖f x‖ ≤ 1) (y x : X) : ‖Gowers.delta y f x‖ ≤ 1 := by
  rw [Gowers.delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)

omit [MeasurableSpace X] in
lemma more_unit (hb : ∀ a x, ‖F a x‖ ≤ 1) (a : Args (J+1) X) (x : X) : ‖more F a x‖ ≤ 1 :=
  delta_unit (hb _) _ _

omit [MeasurableSpace X] in
lemma derivs_unit (hb : ∀ x, ‖f x‖ ≤ 1) (a : Args J X) (x : X) : ‖derivs f a x‖ ≤ 1 := by
  induction J generalizing x with
  | zero => rw [derivs_zero]; exact hb _
  | succ J ih =>
    rw [derivs_succ]
    exact more_unit (fun a y => ih a y) _ _

variable [MeasurableAdd₂ X]

lemma more_measurable (hf : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (more F)) := by
  have ht : Measurable (fun z : Args (J+1) X × X => Fin.tail z.1) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
  have h0 : Measurable (fun z : Args (J+1) X × X => z.1 0) :=
    (measurable_pi_apply _).comp measurable_fst
  exact (hf.comp (ht.prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (hf.comp (ht.prodMk (measurable_snd.add h0))))

lemma derivs_measurable (J : ℕ) (hf : Measurable f) :
    Measurable (Function.uncurry (derivs (J := J) f)) := by
  induction J with
  | zero =>
    change Measurable (fun z : Args 0 X × X => derivs f z.1 z.2)
    simp only [derivs_zero]
    exact hf.comp measurable_snd
  | succ J ih =>
    rw [derivs_succ]
    exact more_measurable ih

theorem derivs_family (J : ℕ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Family (J := J) (derivs f) := by
  refine ⟨derivs_measurable J hf,derivs_unit hb,fun y => Gowers.delta y f,?_,
    delta_unit hb,delta_derivs f⟩
  exact (hf.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp (hf.comp (measurable_snd.add measurable_fst)))

theorem Family.more (h : Family F) : Family (Toral.more F) := by
  obtain ⟨D,hD,hb,he⟩ := h.test
  refine ⟨more_measurable h.meas,more_unit h.unit,D,hD,hb,?_⟩
  intro a y x
  rw [derivs_succ,Toral.more,Toral.more]
  have hs : Gowers.delta y (F (Fin.tail a)) = derivs (D y) (Fin.tail a) :=
    funext (he _ _)
  rw [← hs]
  simp only [Gowers.delta, map_mul,Complex.conj_conj,add_right_comm x (a 0) y]
  ring

#print axioms derivs_family
#print axioms Family.more

end Cyclic.Orders.Toral
end
