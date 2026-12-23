import OrdersGowersHaarFixed
import OrdersGowersHaarProduct

/-! Reflection across one coordinate by Cauchy--Schwarz in the joint
law of the two faces. Diagonal averages have nonnegative real values
whenever at least one direction is present. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


theorem mixed_reflect (i : Fin a) {F : Vertex a → G.Space → ℂ}
    (hm : ∀ w, Measurable (F w)) (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    ‖G.mixed a F‖^2 ≤ ‖G.mixed a (fun w => F (w.erase i))‖ *
      ‖G.mixed a (fun w => F (insert i w))‖ := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ a =>
    have hl : ∀ w, Measurable (side₀ i F w) := fun w => hm _
    have hu : ∀ w, Measurable (side₁ i F w) := fun w => hm _
    rw [G.mixed_split i F,G.mixed_split i (fun w => F (w.erase i)),
      G.mixed_split i (fun w => F (insert i w)),side₀_erase,side₁_erase,side₀_insert,side₁_insert]
    exact G.split_cs_memLp i (G.productAt_measurable hl) (G.productAt_measurable hu)
      (G.productAt_memLp hl (fun _ => hb _)) (G.productAt_memLp hu (fun _ => hb _))

theorem meanCube_eq_measurable (ha : 1 ≤ a) {f : G.Space → ℂ}
    (hm : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    G.meanCube a f = ↑‖G.meanCube a f‖ := by
  cases a with
  | zero => omega
  | succ a =>
    rw [meanCube,G.mixed_split 0]
    have h : ∀ w : Vertex a, Measurable ((fun _ => f) w) := fun _ => hm
    exact G.split_diag_memLp 0 (G.productAt_measurable h) (G.productAt_memLp h (fun _ => hb))

lemma readout_bound {f : G.Space → ℂ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun x => hC _ (Set.mem_univ x)⟩

theorem meanCube_eq (ha : 1 ≤ a) {f : G.Space → ℂ} (hf : Continuous f) :
    G.meanCube a f = ↑‖G.meanCube a f‖ :=
  G.meanCube_eq_measurable ha hf.measurable (G.readout_bound hf)

theorem meanCube_nonneg (ha : 1 ≤ a) {f : G.Space → ℂ} (hf : Continuous f) :
    0 ≤ (G.meanCube a f).re ∧ (G.meanCube a f).im = 0 := by
  rw [G.meanCube_eq ha hf,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨norm_nonneg _,rfl⟩

#print axioms mixed_reflect
#print axioms meanCube_eq

end Cyclic.Orders.Nil.Model
end
