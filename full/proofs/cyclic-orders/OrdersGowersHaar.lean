import OrdersGowersHaarReflection

/-! The mixed Gowers--Cauchy--Schwarz bound for Haar cubes of any order.
After reflection along a set of axes the remaining product ranges over
the assignments to just those axes. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


lemma mixed_iterate (S : Vertex a) {F : Vertex a → G.Space → ℂ}
    (hm : ∀ w, Measurable (F w)) (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    ‖G.mixed a F‖ ^ (2^S.card) ≤
      ∏ v ∈ S.powerset, ‖G.mixed a (Gowers.restrictFaces S v F)‖ := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he : Gowers.restrictFaces ∅ ∅ F = F := by funext w; simp [Gowers.restrictFaces]
    simp [he]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',_root_.pow_mul,prod_powerset_insert hi]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (G.mixed_reflect i hm hb) _)
    rw [mul_pow]
    apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
    · apply (ih (F := fun w => F (w.erase i)) (fun _ => hm _) (fun _ => hb _)).trans_eq
      refine prod_congr rfl fun v hv => ?_
      have hvi : i ∉ v := fun h => hi (mem_powerset.mp hv h)
      have he : Gowers.restrictFaces S v (fun w => F (w.erase i)) =
          Gowers.restrictFaces (insert i S) v F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j = i
        · simp [hj,hvi]
        · simp [hj]
      rw [he]
    · apply (ih (F := fun w => F (insert i w)) (fun _ => hm _) (fun _ => hb _)).trans_eq
      refine prod_congr rfl fun v _ => ?_
      have he : Gowers.restrictFaces S v (fun w => F (insert i w)) =
          Gowers.restrictFaces (insert i S) (insert i v) F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j = i <;> simp [hj]
      rw [he]

theorem mixed_cs_measurable (a : ℕ) {F : Vertex a → G.Space → ℂ}
    (hm : ∀ w, Measurable (F w)) (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    ‖G.mixed a F‖ ^ (2^a) ≤ ∏ w, ‖G.meanCube a (F w)‖ := by
  have h := G.mixed_iterate univ hm hb
  have hr (v : Vertex a) : Gowers.restrictFaces univ v F = fun _ => F v := by
    funext w
    apply congrArg F
    ext j
    simp
  simpa only [card_univ,Fintype.card_fin,powerset_univ,hr,meanCube] using h

theorem mixed_cs (a : ℕ) {F : Vertex a → G.Space → ℂ}
    (h : ∀ w, Continuous (F w)) :
    ‖G.mixed a F‖ ^ (2^a) ≤ ∏ w, ‖G.meanCube a (F w)‖ :=
  G.mixed_cs_measurable a (fun w => (h w).measurable) (fun w => G.readout_bound (h w))

theorem mixed_unit (a : ℕ) {F : Vertex a → G.Space → ℂ}
    (hb : ∀ w x, ‖F w x‖ ≤ 1) : ‖G.mixed a F‖ ≤ 1 := by
  simpa only [mixed,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := G.haarCubes a)
    (Eventually.of_forall (G.productAt_unit hb))

theorem meanCube_unit (a : ℕ) {f : G.Space → ℂ} (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖G.meanCube a f‖ ≤ 1 := G.mixed_unit a fun _ => hb

theorem mixed_at (w : Vertex a) {F : Vertex a → G.Space → ℂ}
    (hm : ∀ v, Measurable (F v)) (hb : ∀ v x, ‖F v x‖ ≤ 1) :
    ‖G.mixed a F‖ ^ (2^a) ≤ ‖G.meanCube a (F w)‖ := by
  apply (G.mixed_cs_measurable a hm (fun v => ⟨1,hb v⟩)).trans
  rw [← mul_prod_erase _ _ (mem_univ w)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one (fun _ _ => norm_nonneg _) fun v _ => G.meanCube_unit a (hb v)

#print axioms mixed_cs_measurable
#print axioms mixed_cs
#print axioms mixed_at
#print axioms meanCube_nonneg
#print axioms fixed_displacement

end Cyclic.Orders.Nil.Model
end
