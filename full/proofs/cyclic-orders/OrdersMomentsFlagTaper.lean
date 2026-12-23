import OrdersMomentsFlagDefs

/-! Short patches with two margins. The chart margin controls carries,
while the local margin makes integer differences unique on the support.
Taking their minimum keeps the same Lipschitz constant in every dimension. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Patch
open CenterGuard
variable {p m : ℕ} {B : ℝ} {u v : Vec m} {U : Fin m → ZMod p}

def localRamp (B : ℝ) (c v : Vec m) := max (B * (1/16 - ‖v-c‖)) 0

def value (B : ℝ) (c v : Vec m) := min (ramp B v) (localRamp B c v)

def cutoff (U : Fin m → ZMod p) (B : ℝ) (c : Vec m) (x : ZMod p) :=
  value B c (tuple U x)

lemma value_nn (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1/2) (c : Vec m) :
    0 ≤ value B c u := le_min (ramp_lo hB hu) (le_max_right _ _)

lemma value_le (B : ℝ) (c u : Vec m) : value B c u ≤ 1 :=
  (min_le_left _ _).trans (ramp_hi _ _)

lemma local_step (hB : 0 ≤ B) (c u v : Vec m) :
    localRamp B c u ≤ B * ‖u-v‖ + localRamp B c v := by
  have h : 1/16 - ‖u-c‖ ≤ ‖u-v‖ + (1/16 - ‖v-c‖) := by
    have := norm_sub_le_norm_sub_add_norm_sub v u c
    rw [norm_sub_rev v u] at this
    linarith
  have ht := mul_le_mul_of_nonneg_left h hB
  rw [mul_add] at ht
  exact max_le (ht.trans (add_le_add le_rfl (le_max_left _ _)))
    (add_nonneg (mul_nonneg hB (norm_nonneg _)) (le_max_right _ _))

lemma value_step (hB : 0 ≤ B) (c u v : Vec m) :
    value B c u ≤ B * ‖u-v‖ + value B c v := by
  unfold value
  rw [min_def (ramp B v)]
  split
  · exact (min_le_left _ _).trans (ramp_step hB u v)
  · exact (min_le_right _ _).trans (local_step hB c u v)

lemma value_support {c : Vec m} (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1/2)
    (h : value B c u ≠ 0) : ‖u-c‖ < 1/16 := by
  have hp := (value_nn hB hu c).lt_of_ne (Ne.symm h)
  by_contra! hn
  have ht := mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hn)
  exact hp.not_ge ((min_le_right _ _).trans (max_le ht le_rfl))

lemma value_wrap {c z : Vec m} (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2)
    (hz : Nil.integral (v-u-z)) (hne : v-u ≠ z) :
    value B c u ≤ B * ‖z‖ ∧ value B c v ≤ B * ‖z‖ := by
  obtain ⟨hx,hy⟩ := wrap hu hv hz hne
  exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left hx hB)),
    (min_le_left _ _).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hy hB))⟩

lemma value_one {c : Vec m} (hB : 32 ≤ B) (hu : ‖u‖ ≤ 1/2 - 1/B)
    (hc : ‖u-c‖ ≤ 1/32) : value B c u = 1 := by
  have hp : 0 < B := by linarith
  have hx : 1 ≤ B * (1/2 - ‖u‖) := (div_le_iff₀' hp).mp (by linarith)
  have hy : 1 ≤ B * (1/16 - ‖u-c‖) := by nlinarith
  rw [value,ramp,min_eq_left hx,localRamp,min_eq_left (hy.trans (le_max_left _ _))]

variable [NeZero p]

theorem valid (U : Fin m → ZMod p) (c : Vec m) (hb : 1 ≤ B) :
    Patch U B (cutoff U B c) := by
  have hB := zero_le_one.trans hb
  have hn (x) := value_nn hB (half U x) c
  refine ⟨hn,fun x => value_le _ _ _,⟨c,?_⟩,?_⟩
  · intro x hx i
    exact (Coord.abs_coord_le (tuple U x - c) i).trans (value_support hB (half U x) hx).le
  refine ⟨affine U,fun x => (half U x).trans (by linarith),fun x => ?_,fun x y z hz => ?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,cutoff,abs_of_nonneg (hn x)]
    exact value_le _ _ _
  simp only [cutoff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x)]
  by_cases he : tuple U y - tuple U x = z
  · subst z
    refine ⟨abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (value_step hB _ _ _),?_⟩,.inl rfl⟩
    rw [norm_sub_rev]
    exact sub_le_iff_le_add.mpr (value_step hB _ _ _)
  obtain ⟨h₁,h₂⟩ := value_wrap (c := c) hB (half U x) (half U y) hz he
  exact ⟨abs_sub_le_iff.mpr ⟨(sub_le_self _ (hn x)).trans h₂,
    (sub_le_self _ (hn y)).trans h₁⟩,.inr h₁⟩

lemma diameter {j : ZMod p → ℝ} (h : Patch U B j) {x y : ZMod p} (hx : j x ≠ 0)
    (hy : j y ≠ 0) (i : Fin m) :
    |tuple U x i - tuple U y i| ≤ 1/8 := by
  obtain ⟨c,hc⟩ := h.localize
  have h₁ := abs_le.mp (hc x hx i)
  have h₂ := abs_le.mp (hc y hy i)
  rw [abs_le]
  constructor <;> linarith

#print axioms valid
#print axioms diameter
end Patch
end Cyclic.Orders.Flag
end
