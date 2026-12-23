import ControlPeriodBounds

/-! Left steps after a bounded change of base point, and gluing at integers. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {F : Vec d → ℂ} {D L η B : ℝ}

lemma move (hc : G.Control D) (hD : 19 ≤ D) (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    (a b c x : Vec d) (ha : ‖a‖ ≤ 16) (hc' : ‖c‖ ≤ 16)
    (hη : η ≤ 1) (hb : ‖b‖ ≤ 3*η) (hd : ‖a-c‖ ≤ 16*η) :
    ‖F (G.mul a (G.mul b x)) - F (G.mul c x)‖ ≤ L * D^13 * η := by
  have h1 := hc.one
  have h0 := zero_le_one.trans h1
  have hp : 0 ≤ η := by linarith [norm_nonneg b]
  have haD : ‖a‖ ≤ D := by linarith
  have hbD : ‖b‖ ≤ D := by linarith
  have hcD : ‖c‖ ≤ D := by linarith
  have hzD : ‖(0 : Vec d)‖ ≤ D := norm_zero.le.trans h0
  have hab : ‖G.mul a b‖ ≤ D^4 := (hc.mul D h1 _ _ haD hbD).trans_eq (by ring)
  have hi : ‖G.inv c‖ ≤ D^4 := (hc.inv D h1 _ hcD).trans_eq (by ring)
  have hh : ‖c‖ ≤ D^4 := hcD.trans (le_self_pow₀ h1 (by decide))
  have he : ‖G.mul a b - c‖ ≤ D^4*η := by
    have h := hc.mul_sub D h1 a b c 0 haD hbD hcD hzD
    rw [Model.mul_zero,sub_zero] at h
    have he : ‖a-c‖+‖b‖ ≤ D*η := by
      linarith [mul_le_mul_of_nonneg_right hD hp]
    exact h.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D * D^2)).trans_eq (by ring))
  have hs : ‖G.mul (G.mul a b) (G.inv c)‖ ≤ D^13*η := by
    have h := hc.mul_sub (D^4) (one_le_pow₀ h1) _ _ _ _ hab hi hh hi
    rw [Model.mul_inv,sub_zero,sub_self,norm_zero,add_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ D * (D^4)^2)).trans_eq (by ring))
  have h := hF.step hL (G.mul (G.mul a b) (G.inv c)) (G.mul c x)
  rw [G.assoc, G.inv_mul_cancel,G.assoc] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hs hL).trans_eq (by ring))

lemma fract_unit (x : ℝ) : Int.fract x ∈ UnitI :=
  ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

/-- The argument only needs a bounded cutoff vanishing at the two ends. -/
structure Cut (B : ℝ) (ρ : ℝ → ℝ) : Prop where
  pos : 0 ≤ B
  size : ∀ {s}, s ∈ UnitI → ‖ρ s‖ ≤ 1
  lip : ∀ {s t}, s ∈ UnitI → t ∈ UnitI → ‖ρ s - ρ t‖ ≤ B * ‖s-t‖
  zero : ρ 0 = 0
  one : ρ 1 = 0

namespace Cut
variable {ρ : ℝ → ℝ} (h : Cut B ρ)
include h

lemma across {s t : ℝ} (hst : ⌊s⌋ < ⌊t⌋) :
    ‖ρ (Int.fract s)‖ + ‖ρ (Int.fract t)‖ ≤ B * ‖t-s‖ := by
  have hu := fract_unit s
  have hv := fract_unit t
  have h1 := h.lip (s := 1) (show (1 : ℝ) ∈ UnitI from ⟨zero_le_one,le_rfl⟩) hu
  have h2 := h.lip hv (t := 0) (show (0 : ℝ) ∈ UnitI from ⟨le_rfl,zero_le_one⟩)
  rw [h.one,zero_sub,norm_neg,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)] at h1
  rw [h.zero,sub_zero,sub_zero,Real.norm_of_nonneg hv.1] at h2
  have hi : (⌊s⌋:ℝ) + 1 ≤ (⌊t⌋:ℝ) := by exact_mod_cast hst
  apply (add_le_add h1 h2).trans
  rw [← mul_add,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Int.fract_add_floor s, Int.fract_add_floor t,le_abs_self (t-s)]) h.pos

lemma seam {s t : ℝ} (hst : ⌊s⌋ ≠ ⌊t⌋) :
    ‖ρ (Int.fract s)‖ + ‖ρ (Int.fract t)‖ ≤ B * ‖t-s‖ := by
  rcases lt_or_gt_of_ne hst with he|he
  · exact h.across he
  rw [add_comm,norm_sub_rev t s]
  exact h.across he

end Cut

lemma weighted_diff {z w : ℂ} {a b : ℝ} (hz : ‖z‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a:ℂ)*z - (b:ℂ)*w‖ ≤ ‖a-b‖ + ‖z-w‖ := by
  have he : (a:ℂ)*z - (b:ℂ)*w = ((a-b:ℝ):ℂ)*z + (b:ℂ)*(z-w) := by
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hz)
    (mul_le_of_le_one_left (norm_nonneg _) hb)

#print axioms move
#print axioms Cut.seam
end Cyclic.Control.Period
