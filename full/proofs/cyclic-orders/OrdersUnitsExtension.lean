import OrdersUnitsCompact
import Mathlib.Topology.DiscreteSubset

/-! A compact set of representatives prevents a short displacement
from leaving the subgroup. Extend the pulled-back decoder by the
real-coordinate extension theorem and clip to the unit disc. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units.Cover
open Sharp.Vertical
open scoped ContDiff
set_option autoImplicit false
variable {d e : ℕ} {U : Model e} {G : Model d} (P : Cover U G)

lemma small_displacement {C : Set (Vec e)} (hC : IsCompact C) (hS : ∀ x ∈ C, P.Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ b, ‖b‖ < δ →
      U.EquivMod (U.mul b x) y → P.Inside b := by
  let bad := {z : Vec e | integral z ∧ ¬ P.Inside z}
  have closed : IsClosed bad :=
    isClosed_of_subset_discrete_closed (t := {z | integral z}) (fun _ hz => hz.1)
      (isDiscrete_iff_discreteTopology.mpr U.lattice_discrete) isClosed_integral
  let f : Vec e × Vec e × Vec e → Vec e :=
    fun p => U.mul (U.inv p.2.2) (U.mul p.1 p.2.1)
  have hc : Continuous f := U.continuous_mul.comp
    ((U.continuous_inv.comp continuous_snd.snd).prodMk
      (U.continuous_mul.comp (continuous_fst.prodMk continuous_snd.fst)))
  have he : {(0 : Vec e)} ×ˢ (C ×ˢ C) ⊆ f ⁻¹' badᶜ := by
    rintro ⟨b,x,y⟩ ⟨hb,hx,hy⟩
    obtain rfl : b = 0 := hb
    intro h
    apply h.2
    change P.Inside (U.mul (U.inv y) (U.mul 0 x))
    rw [U.zero_mul]
    exact P.mul (P.inv (hS y hy)) (hS x hx)
  obtain ⟨A,_,ha,_,ha',hc',h⟩ := generalized_tube_lemma isCompact_singleton
    (hC.prod hC) (closed.isOpen_compl.preimage hc) he
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ha 0 (ha' rfl)
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro x hx y hy b hb hxy
  have hb' : b ∈ A := hball (by
    simpa only [Metric.mem_ball,dist_zero_right] using (lt_min_iff.mp hb).1)
  have hh : ¬ (integral (f (b,x,y)) ∧ ¬ P.Inside (f (b,x,y))) :=
    h (show (b,x,y) ∈ A ×ˢ _ from ⟨hb',hc' ⟨hx,hy⟩⟩)
  have hz : P.Inside (f (b,x,y)) := by
    by_contra hn
    exact hh ⟨hxy.symm,hn⟩
  have hi := P.mul (P.mul (hS _ hy) hz) (P.inv (hS _ hx))
  simp only [f,U.mul_inv_cancel,U.mul_inv_cancel_right] at hi
  exact hi

lemma local_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b, ‖b‖ ≤ 1 → ‖P.map b‖ ≤ K * ‖b‖ := by
  have h : ContDiff ℝ ∞ P.map := G.smooth_exp.comp
    ((extendQ P.q).toContinuousLinearMap.contDiff.comp U.smooth_log)
  obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec e) 1) (isCompact_closedBall _ _)
  refine ⟨K,K.coe_nonneg,fun b hb => ?_⟩
  have hl := hK.dist_le_mul b (by simpa [Metric.mem_closedBall] using hb)
    0 (by simp [Metric.mem_closedBall])
  simpa only [P.map_zero,dist_zero_right] using hl

theorem inverse_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, P.Inside x → ∀ y, P.Inside y →
      G.dist (P.map x) (P.map y) ≤ B * U.dist x y := by
  obtain ⟨S,hS,hs,hrep⟩ := P.compact_reps
  obtain ⟨δ,hδ,hδ₁,hmove⟩ := P.small_displacement hS hs
  obtain ⟨K,hK,hL⟩ := P.local_bound
  obtain ⟨C,hC⟩ := U.stepBound_exists
  have hc := hC.pos
  let B := max (K*C) (2*C/δ)
  refine ⟨B,le_max_of_le_left (by positivity),fun u hu v hv => ?_⟩
  obtain ⟨x,hx,hux⟩ := hrep _ hu
  obtain ⟨y,hy,hvy⟩ := hrep _ hv
  rw [G.dist_congr (P.map_equiv hu (hs x hx) hux) (P.map_equiv hv (hs y hy) hvy),
    U.dist_congr hux hvy]
  let r := U.dist x y
  have hr : 0 ≤ r := U.dist_nonneg x y
  change _ ≤ B * r
  by_cases hsmall : C*r < δ
  · obtain ⟨b,he,hb⟩ := hC.displacement (x:=x) (y:=y) (hsmall.trans_le hδ₁)
    have hbd := hb.trans_lt hsmall
    have hi := hmove x hx y hy b hbd he
    have hev := P.map_equiv (P.mul hi (hs x hx)) (hs y hy) he
    rw [P.map_mul hi (hs x hx)] at hev
    rw [G.dist_congr (.refl _) hev.symm]
    apply (G.dist_step _ _).trans
    exact ((hL b (hbd.le.trans hδ₁)).trans (mul_le_mul_of_nonneg_left hb hK)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  have hd (z : Vec d) : G.dist 0 z ≤ 1 := by
    obtain ⟨w,he,hw⟩ := G.fundamental z
    rw [G.dist_congr (.refl _) he]
    simpa using (G.dist_step w 0).trans hw.norm_le
  have hxy : G.dist (P.map x) (P.map y) ≤ 2 := by
    have h₁ := hd (P.map x)
    rw [G.dist_symm] at h₁
    linarith only [G.dist_triangle (P.map x) 0 (P.map y),h₁,hd (P.map y)]
  apply hxy.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by norm_num)

theorem extend (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F, G.Decoder 1 L F → ∃ A, U.Decoder 1 B A ∧
      ∀ x, P.Inside x → A x = F (P.map x) := by
  obtain ⟨K,hK,h⟩ := P.inverse_bound
  refine ⟨Real.sqrt 2 * (L*K),by positivity,fun F hF => ?_⟩
  obtain ⟨A,hA,he⟩ := U.extend_decoder (fun x : {v // P.Inside v} => x.val)
    (fun x => F (P.map x.val)) (show 0 ≤ L*K by positivity) (fun _ => hF.1 _) (by
      intro x y
      rw [mul_assoc]
      exact (hF.2 _ _).trans (mul_le_mul_of_nonneg_left (h _ x.property _ y.property) hL))
  exact ⟨A,hA,fun x hx => he ⟨x,hx⟩⟩

#print axioms small_displacement
#print axioms inverse_bound
#print axioms extend
end Cyclic.Orders.Nil.Units.Cover
end
