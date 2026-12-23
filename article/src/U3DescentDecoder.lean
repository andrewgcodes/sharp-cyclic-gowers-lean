import U3DescentCost

/-! All guesses use the same ambient points. The chart estimate controls
the samples, and the bounded decoder extension applies simultaneously. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord Finset
open scoped Classical
set_option autoImplicit false

variable {n p d : ℕ} {C : ℝ} {α β lo : Vec d} {s v : Fin d → ℤ}
    {a a' y y' : ZMod p} {D : Finset (ZMod p)}

lemma sample_step {ρ : ℝ} (hv : Small n v) (hρ : ρ < 1/16)
    (h : Chart ρ (site C α β s a y) (site C α β s a' y')) :
    ‖sample C α β s v a y - sample C α β s v a' y'‖ ≤
      (1+8*(2+(d:ℝ)*(11+2*(2:ℝ)^n)))*ρ := by
  have hc : |clock y-clock y'| ≤ ρ := by
    rw [abs_sub_comm]
    simpa only [site,point_s,mix_clk] using h.clock
  have hd := (cutoff_lip y y' (hc.trans (by linarith))).trans hc
  have he := (h.angle_near C α hv).phase
  have hm : ‖(Gowers.cutoff y':ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Gowers.cutoff,Real.norm_of_nonneg (Gowers.circleCut_nonneg _)]
    exact Gowers.circleCut_le _
  unfold sample
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((Gowers.cutoff y':ℂ) * Gowers.e (angle C α v (site C α β s a y))) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,phase_norm,mul_one,add_mul,one_mul,mul_assoc]
  exact add_le_add hd ((mul_le_of_le_one_left (norm_nonneg _) hm).trans he)

variable [NeZero p]

theorem sample_lip (C : ℝ) (α : Vec d) (hq : Quarter D β s lo) (hv : Small n v)
    (ha : a ∈ D) (ha' : a' ∈ D) (y y' : ZMod p) :
    ‖sample C α β s v a y - sample C α β s v a' y'‖ ≤
      lip n d * H.dist (site C α β s a y) (site C α β s a' y') := by
  let x := site C α β s a y
  let x' := site C α β s a' y'
  have hδ := H.dist_nonneg x x'
  have hc := lip_large n d
  by_cases h : 3 * x.dist x' < 1/16
  · by_cases hy : Gowers.cutoff y ≠ 0 ∨ Gowers.cutoff y' ≠ 0
    · obtain ⟨b,he,hb⟩ := H.displacement (x := x) (y := x') (by linarith)
      have hz := site_chart (C := C) (α := α) hq ha ha' hy he (hb.trans_lt h)
      apply (sample_step hv (hb.trans_lt h) hz).trans
      apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      rw [← mul_assoc,mul_comm _ (3:ℝ)]
      exact mul_le_mul_of_nonneg_right (total_le n d) hδ
    · push Not at hy
      simp only [sample,hy.1,hy.2,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
      exact mul_nonneg (by linarith only [hc]) hδ
  · have ht : (1:ℝ)/48 ≤ x.dist x' := by linarith
    apply (norm_sub_le _ _).trans
    apply (add_le_add (sample_norm _ _ _ _ _ _ _) (sample_norm _ _ _ _ _ _ _)).trans
    exact (by norm_num : (1:ℝ)+1 ≤ 96*(1/48)).trans (mul_le_mul hc ht (by norm_num) (by linarith))

def truncate (n : ℕ) (v : Fin d → ℤ) : Fin d → ℤ :=
  if Small n v then v else 0

lemma truncate_small (n : ℕ) (v : Fin d → ℤ) : Small n (truncate n v) := by
  unfold truncate
  split
  · assumption
  · intro i; simp

/-- Outside the valid integer box use the zero guess, so that the bounds
are uniform even on the whole (infinite) index type. -/
theorem decoders (n : ℕ) (C : ℝ) (α : Vec d) (hq : Quarter D β s lo) :
    ∃ F : (Fin d → ℤ) → H (dim d) → ℂ, (∀ v, H.Decoder 1 (Real.sqrt 2 * lip n d) (F v)) ∧
      ∀ v, Small n v → ∀ a ∈ D, ∀ y, F v (site C α β s a y) = sample C α β s v a y := by
  let pts := fun z : D × ZMod p => site C α β s z.1.val z.2
  let vals := fun u (z : D × ZMod p) => sample C α β s (truncate n u) z.1.val z.2
  have hl : 0 ≤ lip n d := le_trans (by norm_num) (lip_large n d)
  have ht (u : Fin d → ℤ) := H.extend_decoder pts (vals u) hl
    (fun _ => sample_norm _ _ _ _ _ _ _)
    (fun z z' => sample_lip C α hq (truncate_small n u) z.1.property z'.1.property z.2 z'.2)
  choose F hF he using ht
  refine ⟨F,hF,?_⟩
  intro u hu a ha y
  simpa only [pts,vals,truncate,if_pos hu] using he u (⟨a,ha⟩,y)

#print axioms sample_lip
#print axioms decoders

end Cyclic.U3.Guess
