import OrdersCoordMetric

/-! A smooth lattice-preserving left inverse on the ambient coordinates
gives a Lipschitz inverse on the image of the compact quotients. The
inverse need not preserve multiplication off that image. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open scoped Classical ContDiff NNReal
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

private lemma uniform_small (f : Vec d × Vec d × Vec e → Vec e) (hf : Continuous f)
    (h0 : ∀ x y, f (x,y,0) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y b, InBox x → InBox y → ‖b‖ < δ → ‖f (x,y,b)‖ < 1 := by
  let S := Metric.closedBall (0 : Vec d × Vec d × Vec e) 1
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf.continuousOn) 1 zero_lt_one
  refine ⟨min η 1,lt_min hη zero_lt_one,min_le_right _ _,fun x y b hx hy hb => ?_⟩
  have hm (z : Vec e) (hz : ‖z‖ ≤ 1) : (x,y,z) ∈ S := by
    simp [S,Metric.mem_closedBall,Prod.norm_def,hx.norm_le,hy.norm_le,hz]
  have hd : dist (x,y,b) (x,y,(0 : Vec e)) < η := by
    simpa [Prod.dist_eq] using (lt_min_iff.mp hb).1
  have he := h _ (hm b (lt_min_iff.mp hb).2.le) _ (hm 0 (by simp)) hd
  rwa [h0,dist_zero_right] at he

structure Retraction (φ : G.Hom J) (L : Vec e → Vec d) : Prop where
  cont : Continuous φ.toFun
  smooth : ContDiff ℝ ∞ L
  left : ∀ x, L (φ.toFun x) = x
  lattice : ∀ x, integral x → integral (L x)

namespace Retraction
variable {φ : G.Hom J} {L : Vec e → Vec d} (h : Retraction φ L)

def move (φ : G.Hom J) (x y : Vec d) (b : Vec e) :=
  J.mul (J.inv (φ.toFun y)) (J.mul b (φ.toFun x))

def defect (φ : G.Hom J) (L : Vec e → Vec d) (z : Vec e) :=
  J.mul (J.inv z) (φ.toFun (L z))

include h

theorem zero : L 0 = 0 := by rw [← φ.zero,h.left]

theorem detects {x : Vec d} (hx : integral (φ.toFun x)) : integral x := by
  simpa only [h.left] using h.lattice _ hx

theorem equiv_iff (x y : Vec d) : J.EquivMod (φ.toFun x) (φ.toFun y) ↔ G.EquivMod x y := by
  refine ⟨fun hx => h.detects ?_,φ.equiv⟩
  rw [φ.mul,φ.inv]
  exact hx

theorem gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y b, InBox x → InBox y → ‖b‖ < δ →
      ‖defect φ L (move φ x y b)‖ < 1 := by
  have hc : Continuous (defect φ L) :=
    J.continuous_mul.comp (J.continuous_inv.prodMk (h.cont.comp h.smooth.continuous))
  have hm : Continuous (fun p : Vec d × Vec d × Vec e => move φ p.1 p.2.1 p.2.2) :=
    J.continuous_mul.comp
      ((J.continuous_inv.comp (h.cont.comp continuous_snd.fst)).prodMk
        (J.continuous_mul.comp (continuous_snd.snd.prodMk (h.cont.comp continuous_fst))))
  refine uniform_small _ (hc.comp hm) fun x y => ?_
  change defect φ L (move φ x y 0) = 0
  rw [move,J.zero_mul,← φ.inv,← φ.mul,defect,h.left,J.inv_mul]

theorem lift_small {x y : Vec d} {b : Vec e}
    (he : J.EquivMod (J.mul b (φ.toFun x)) (φ.toFun y))
    (hb : ‖defect φ L (move φ x y b)‖ < 1) : G.EquivMod y (G.mul (L b) x) := by
  let z := move φ x y b
  have hz : integral z := he.symm
  have hv := h.lattice z hz
  have hd : defect φ L z = 0 :=
    integral_small (J.mul_integral (J.inv_integral hz) (φ.lattice _ hv)) hb
  have hf : φ.toFun (L z) = z := by
    rw [← J.mul_inv_cancel z (φ.toFun (L z)),show J.mul (J.inv z) (φ.toFun (L z)) = 0 from hd,
      J.mul_zero]
  have ha : φ.toFun (G.mul (G.mul y (L z)) (G.inv x)) = b := by
    rw [φ.mul,φ.mul,φ.inv,hf]
    unfold z move
    rw [J.mul_inv_cancel,J.mul_inv_cancel_right]
  have hl := congrArg L ha
  rw [h.left] at hl
  rw [← hl,G.inv_mul_cancel_right]
  exact G.equiv_mul hv _

theorem local_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b, ‖b‖ ≤ 1 → ‖L b‖ ≤ K * ‖b‖ := by
  obtain ⟨K,hK⟩ := h.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec e) 1) (isCompact_closedBall _ _)
  refine ⟨K,K.coe_nonneg,fun b hb => ?_⟩
  have hl := hK.dist_le_mul b (by simpa [Metric.mem_closedBall] using hb)
    0 (by simp [Metric.mem_closedBall])
  simpa [h.zero] using hl

theorem inverse_lip :
    ∃ K : ℝ≥0, ∀ x y, G.dist x y ≤ (K:ℝ) * J.dist (φ.toFun x) (φ.toFun y) := by
  obtain ⟨δ,hδ,hδ₁,hs⟩ := h.gap
  obtain ⟨K,hK,hL⟩ := h.local_bound
  obtain ⟨C,hC⟩ := J.stepBound_exists
  have hc := hC.pos
  let B := max (K*C) (2*C/δ)
  have hB : 0 ≤ B := le_max_of_le_left (by positivity)
  refine ⟨⟨B,hB⟩,fun u v => ?_⟩
  obtain ⟨x,hux,hx⟩ := G.fundamental u
  obtain ⟨y,hvy,hy⟩ := G.fundamental v
  rw [G.dist_congr hux hvy,J.dist_congr (φ.equiv hux) (φ.equiv hvy)]
  let r := J.dist (φ.toFun x) (φ.toFun y)
  have hr : 0 ≤ r := J.dist_nonneg _ _
  change G.dist x y ≤ B * r
  by_cases hsmall : C*r < δ
  · obtain ⟨b,he,hb⟩ := hC.displacement (x:=φ.toFun x) (y:=φ.toFun y) (hsmall.trans_le hδ₁)
    have hbd := hb.trans_lt hsmall
    have hev := h.lift_small he (hs x y b hx hy hbd)
    rw [G.dist_congr (.refl x) hev]
    apply (G.dist_step _ _).trans
    exact ((hL b (hbd.le.trans hδ₁)).trans (mul_le_mul_of_nonneg_left hb hK)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  · have hu (z : Vec d) (hz : InBox z) : G.dist 0 z ≤ 1 := by
      simpa using (G.dist_step z 0).trans hz.norm_le
    have hxy : G.dist x y ≤ 2 := by
      have h₁ := hu x hx
      rw [G.dist_symm] at h₁
      linarith only [G.dist_triangle x 0 y,h₁,hu y hy]
    apply hxy.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by norm_num)

#print axioms lift_small
#print axioms inverse_lip
end Retraction
end Cyclic.Orders.Nil.Tri
end
