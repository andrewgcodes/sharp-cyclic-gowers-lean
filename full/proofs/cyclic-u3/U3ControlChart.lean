import U3ControlBlocks

/-! Lattice invariance and displacement estimates in the reduced chart. -/
noncomputable section
namespace Cyclic.U3.Period
open Coord Control.Period
set_option autoImplicit false
variable {d : ℕ}

lemma reducedZ_right (x y : H (d+1)) (hy : y.Lattice) (i : Fin (d+1)) :
    ∃ m : ℤ, reducedZ (x*y) i = reducedZ x i + m := by
  obtain ⟨a,ha⟩ := hy.1 i
  obtain ⟨b,hb⟩ := hy.2.1 i
  obtain ⟨c,hc⟩ := hy.2.2 i
  refine ⟨c - b*(⌊x.s i⌋ + a),?_⟩
  simp only [reducedZ,H.mul_z,H.mul_t,H.mul_s,Pi.add_apply,Pi.mul_apply,ha,hb,hc,
    Int.floor_add_intCast,Int.cast_add,Int.cast_mul,Int.cast_sub]
  ring

lemma correction_right (q : Fin d → Correction) (x y : H (d+1)) (hy : y.Lattice) (a : H d) :
    ∃ z : H d, z.Lattice ∧ correction q (x*y) * a = correction q x * a * z := by
  choose m hm using reducedZ_right x y hy
  have hs (i : Fin (d+1)) : Int.fract ((x*y).s i) = Int.fract (x.s i) := by
    obtain ⟨r,hr⟩ := hy.1 i
    rw [H.mul_s,Pi.add_apply,hr,Int.fract_add_intCast]
  simp only [H.mul_s,Pi.add_apply] at hs
  refine ⟨⟨0,0,fun i => ↑(m i.succ)⟩,⟨integral_zero,integral_zero,fun i => ⟨_,rfl⟩⟩,?_⟩
  ext i <;> simp only [H.mul_s,H.mul_t,H.mul_z,correction,Pi.add_apply,Pi.mul_apply,
    Pi.zero_apply,hs,hm,Correction.center] <;> ring

lemma reducedZ_left (x y : H (d+1)) (i : Fin (d+1)) (h : ⌊(y*x).s i⌋ = ⌊x.s i⌋) :
    |reducedZ (y*x) i - reducedZ x i| ≤ 2 * ‖y‖ := by
  have he : reducedZ (y*x) i - reducedZ x i = y.z i + Int.fract (x.s i) * y.t i := by
    rw [reducedZ,reducedZ,h]
    simp only [Int.fract,H.mul_z,H.mul_t,Pi.add_apply,Pi.mul_apply]
    ring
  rw [he,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (y.abs_z i)
    (mul_small (abs_unit (fract_unit _)) (y.abs_t i)))

lemma correction_step (q : Fin d → Correction) (x y : H (d+1)) (b : H d)
    {η : ℝ} (hy : ‖y‖ ≤ η) (hb : ‖b‖ ≤ η)
    (h : ∀ i, ⌊(y*x).s i⌋ = ⌊x.s i⌋) :
    ‖correction q (y*x) * b * (correction q x)⁻¹‖ ≤ 9 * η := by
  let a := correction q (y*x) * b * (correction q x)⁻¹
  have he (i : Fin d) : |a.s i| ≤ 9*η ∧ |a.t i| ≤ 9*η ∧ |a.z i| ≤ 9*η := by
    have hv : |Int.fract ((y*x).s i.succ) - Int.fract (x.s i.succ)| ≤ η := by
      rw [Int.fract,Int.fract,h,sub_sub_sub_cancel_right,H.mul_s,Pi.add_apply,
        add_sub_cancel_right]
      exact (y.abs_s _).trans hy
    have hz := (reducedZ_left x y i.succ (h i.succ)).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
    simpa only [a,correction,H.mul_s,H.mul_t,H.mul_z,H.inv_s,H.inv_t,H.inv_z,Pi.add_apply,
      Pi.mul_apply,Pi.neg_apply,sub_eq_add_neg] using
      correction_bound (q i) (fract_unit _) (fract_unit _) hv
        ((b.abs_s i).trans hb) ((b.abs_t i).trans hb) ((b.abs_z i).trans hb) hz
  have hp : 0 ≤ 9*η := mul_nonneg (by norm_num) (b.nonneg.trans hb)
  rw [H.norm_def,max_le_iff,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_⟩
  · exact (Real.norm_eq_abs _).le.trans (he i).1
  · exact (Real.norm_eq_abs _).le.trans (he i).2.1
  exact (Real.norm_eq_abs _).le.trans (he i).2.2

def observe (F : H d → ℂ) (ρ : ℝ → ℝ) (q : Fin d → Correction)
    (a : H d) (x : H (d+1)) := (gate ρ x.s : ℂ) * F (correction q x * a)

lemma observe_bound {F : H d → ℂ} {L : ℝ} (hF : H.Decoder 1 L F)
    (ρ : ℝ → ℝ) (q : Fin d → Correction) (a : H d) (x : H (d+1)) :
    ‖observe F ρ q a x‖ ≤ ‖gate ρ x.s‖ := by
  rw [observe,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (hF.1 _)

lemma observe_right {F : H d → ℂ} (hF : H.Invariant F)
    (ρ : ℝ → ℝ) (q : Fin d → Correction) (a b : H d) (x y : H (d+1))
    (hb : b.Lattice) (hy : y.Lattice) :
    observe F ρ q (a*b) (x*y) = observe F ρ q a x := by
  obtain ⟨z,hz,he⟩ := correction_right q x y hy a
  rw [observe,observe,H.mul_s,gate_int _ _ _ hy.1,← mul_assoc,hF _ b hb,he,hF _ z hz]

#print axioms correction_right
#print axioms correction_step
#print axioms observe_right
end Cyclic.U3.Period
