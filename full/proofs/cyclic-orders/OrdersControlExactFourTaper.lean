import OrdersControlExactFourDefs
import OrdersFibreExactFourCenter

/-! A common taper for centered lifted characters. If a shift changes
an integer representative, both amplitudes are bounded by the size
of that shift times the reciprocal margin. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace CenterGuard
open Sharp (eps)
variable {p d L : ℕ}

def tuple (U : Fin d → ZMod p) (x : ZMod p) : Vec d := fun i => center (U i*x)
def ramp (B : ℝ) (v : Vec d) := min 1 (B*(1/2-‖v‖))
def weight (U : Fin d → ZMod p) (B : ℝ) (x : ZMod p) : ℂ := ramp B (tuple U x)

lemma half (U : Fin d → ZMod p) (x : ZMod p) : ‖tuple U x‖ ≤ 1/2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact center_bound _

lemma affine [NeZero p] (U : Fin d → ZMod p) : AffineLift (tuple U) := by
  intro x y i
  let a := U i
  have he : ((center (a*x) + center (a*y) - center (a*(x+y)) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,center_circle,center_circle,center_circle,
      mul_add,map_add,sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hm
  exact ⟨m,hm.symm⟩

variable {B : ℝ} {u v z : Vec d}

lemma ramp_lo (hb : 0 ≤ B) (hu : ‖u‖ ≤ 1/2) : 0 ≤ ramp B u :=
  le_min zero_le_one (mul_nonneg hb (sub_nonneg.mpr hu))

lemma ramp_hi (B : ℝ) (v : Vec d) : ramp B v ≤ 1 := min_le_left _ _

lemma ramp_step (hb : 0 ≤ B) (u v : Vec d) : ramp B u ≤ B*‖u-v‖ + ramp B v := by
  unfold ramp
  rw [min_def 1 (B*(1/2-‖v‖))]
  split
  · exact (min_le_left _ _).trans (le_add_of_nonneg_left (mul_nonneg hb (norm_nonneg _)))
  apply (min_le_right _ _).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hb
  have h := norm_sub_norm_le v u
  rw [norm_sub_rev] at h
  linarith

lemma wrap (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2)
    (hz : Nil.integral (v-u-z)) (hne : v-u ≠ z) :
    1/2-‖u‖ ≤ ‖z‖ ∧ 1/2-‖v‖ ≤ ‖z‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  obtain ⟨m,hm⟩ := hz i
  have hmn : m ≠ 0 := by intro e;exact hi (by rw [hm,e,Int.cast_zero];rfl)
  have h₁ : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hmn
  rw [← hm] at h₁
  have h := (h₁.trans (Coord.abs_coord_le (v-u-z) i)).trans
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
  constructor <;> linarith

theorem stable [NeZero p] (U : Fin d → ZMod p) (hb : 1 ≤ B) :
    Stable B (tuple U) (weight U B) := by
  have hp := zero_le_one.trans hb
  refine ⟨affine U,fun x => (half U x).trans (by linarith),fun x => ?_,fun x y z hz => ?_⟩
  · rw [weight,Complex.norm_real,Real.norm_of_nonneg (ramp_lo hp (half U x))]
    exact ramp_hi _ _
  simp only [weight,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ramp_lo hp (half U x))]
  by_cases he : tuple U y - tuple U x = z
  · subst z
    refine ⟨abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (ramp_step hp _ _),?_⟩,.inl rfl⟩
    rw [norm_sub_rev]
    exact sub_le_iff_le_add.mpr (ramp_step hp _ _)
  obtain ⟨hx,hy⟩ := wrap (half U x) (half U y) hz he
  have h₁ := (min_le_right (1:ℝ) _).trans (mul_le_mul_of_nonneg_left hx hp)
  have h₂ := (min_le_right (1:ℝ) _).trans (mul_le_mul_of_nonneg_left hy hp)
  exact ⟨abs_sub_le_iff.mpr ⟨(sub_le_self _ (ramp_lo hp (half U x))).trans h₂,
    (sub_le_self _ (ramp_lo hp (half U y))).trans h₁⟩,.inr h₁⟩

#print axioms stable
end CenterGuard
end Cyclic.Orders.NearFour.Exact
end
