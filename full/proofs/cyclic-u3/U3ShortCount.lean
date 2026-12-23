import U3ShortPivot
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval

/-! Counting in the original box. A projected point in the smaller box
has a centered lift and enough distinct translates in the pivot direction.
When the pivot is longer than the original radius that lift must be zero. -/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
set_option autoImplicit false

variable {ι : Type} {Λ : Submodule ℤ (ι → ℤ)} {R : ℝ}

def box (Λ : Submodule ℤ (ι → ℤ)) (R : ℝ) : Set (ι → ℤ) :=
  {x | x ∈ Λ ∧ Inside R x}

theorem box_finite [Fintype ι] (Λ : Submodule ℤ (ι → ℤ)) (R : ℝ) :
    (box Λ R).Finite := by
  let I := Set.Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)
  have he : (Set.univ.pi (fun _ : ι => I)).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply he.subset
  intro x hx i _
  have hu := hx.2 i
  rw [← natAbs_real] at hu
  have h := Nat.le_floor hu
  change -(⌊R⌋₊:ℤ) ≤ x i ∧ x i ≤ (⌊R⌋₊:ℤ)
  omega

theorem box_pos [Fintype ι] (Λ : Submodule ℤ (ι → ℤ)) (hR : 0 ≤ R) :
    0 < (box Λ R).ncard := by
  apply (Set.ncard_pos (box_finite _ _)).mpr
  exact ⟨0,Λ.zero_mem,fun _ => by simpa⟩

namespace Pivot
variable (p : Pivot Λ)

theorem has_lift (y : p.image) :
    ∃ x : Λ, p.project x = y ∧ |(x.val p.e : ℝ)| ≤ (p.len : ℝ)/2 := by
  obtain ⟨x,rfl⟩ := p.project_onto y
  exact ⟨p.center x,p.project_center x,p.center_entry x⟩

def lift (y : p.image) : Λ := (p.has_lift y).choose

theorem lift_eq (y : p.image) : p.project (p.lift y) = y := (p.has_lift y).choose_spec.1

theorem lift_bound (y : p.image) : |((p.lift y).val p.e : ℝ)| ≤ (p.len : ℝ)/2 :=
  (p.has_lift y).choose_spec.2

def radius (R : ℝ) : ℝ := p.len * R / 2

theorem radius_pos (hR : 0 < R) : 0 < p.radius R := by
  have := p.posR
  unfold radius
  positivity

theorem lift_inside {y : p.image} (hy : Inside (p.radius R) y.val) :
    Inside ((R+p.len)/2) (p.lift y).val := by
  intro i
  have h := p.center_estimate (p.lift_bound y) i
  rw [p.lift_eq] at h
  have hu : |(y.val i : ℝ)| ≤ p.len * R / 2 := hy i
  apply le_of_mul_le_mul_left _ p.posR
  linarith only [h,hu]

theorem lift_zero {y : p.image} (hy : Inside (p.radius R) y.val)
    (h : R < p.len) : p.lift y = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := p.lower _ hn
  linarith only [hi,p.lift_inside hy i,h]

def copies (R : ℝ) : ℕ := ⌊R/(4*p.len)⌋₊ + 1

theorem copies_pos : 0 < p.copies R := Nat.succ_pos _

theorem copies_cover (R : ℝ) : R ≤ (4:ℝ) * p.len * p.copies R := by
  have hp := p.posR
  have h : R / (4*p.len) < (p.copies R : ℝ) := by
    simpa only [copies, Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (R/(4*p.len))
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp h).le

theorem copies_small (hR : 0 < R) (a : Fin (p.copies R)) :
    (a.val : ℝ) * p.len ≤ R/4 := by
  have hp := p.posR
  have h : a.val ≤ ⌊R/(4*p.len)⌋₊ := Nat.le_of_lt_succ a.isLt
  have he := (Nat.cast_le (α := ℝ) |>.mpr h).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity)] at he
  linarith only [he]

def translated (y : p.image) (a : ℕ) : Λ := p.lift y + (a : ℤ) • p.v

theorem translated_eq (y : p.image) (a : ℕ) : p.project (p.translated y a) = y := by
  rw [translated,map_add,map_smul,p.kill,smul_zero,add_zero,p.lift_eq]

theorem translated_injective {x y : p.image} {a b : ℕ}
    (h : p.translated x a = p.translated y b) : x = y ∧ a = b := by
  have he := congrArg p.project h
  rw [p.translated_eq,p.translated_eq] at he
  subst y
  unfold translated at h
  have hc := congrArg (fun u : Λ => u.val p.e) (add_left_cancel h)
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,p.entry] at hc
  have hn : (p.len : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
  exact ⟨rfl, Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hn hc)⟩

theorem translated_inside (hR : 0 < R) {y : p.image} (hy : Inside (p.radius R) y.val)
    (a : Fin (p.copies R)) : Inside R (p.translated y a.val).val := by
  intro j
  rw [translated,Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.val)]
  have ha := p.copies_small hR a
  have hv := mul_le_mul_of_nonneg_left (p.upper j) (Nat.cast_nonneg (α := ℝ) a.val)
  have hu := p.lift_inside hy j
  by_cases h : R < p.len
  · rw [p.lift_zero hy h,Submodule.coe_zero,Pi.zero_apply,Int.cast_zero,abs_zero]
    linarith only [hR,ha,hv]
  · by_cases hz : a.val = 0
    · rw [hz,Nat.cast_zero,zero_mul,add_zero]
      linarith only [h,hu]
    · have h₁ : (1:ℝ) ≤ a.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have h₂ := mul_le_mul_of_nonneg_right h₁ p.posR.le
      linarith only [hu,ha,hv,h₂,hR]

/-- A literal injection into the old box; no volume or determinant estimate. -/
theorem box_count [Fintype ι] (hR : 0 < R) :
    p.copies R * (box p.image (p.radius R)).ncard ≤ (box Λ R).ncard := by
  let f : Fin (p.copies R) × box p.image (p.radius R) → box Λ R := fun a =>
    let y : p.image := ⟨a.2.val,a.2.property.1⟩
    ⟨(p.translated y a.1.val).val,(p.translated y a.1.val).property,
      p.translated_inside hR (y := y) a.2.property.2 a.1⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : p.translated ⟨x.val,x.property.1⟩ i.val =
        p.translated ⟨y.val,y.property.1⟩ j.val := Subtype.ext (congrArg (fun a : box Λ R => a.val) h)
    obtain ⟨hxy,hij⟩ := p.translated_injective he
    exact Prod.ext (Fin.ext hij) (Subtype.ext (congrArg (fun a : p.image => a.val) hxy))
  have : Finite (box Λ R) := (box_finite Λ R).to_subtype
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hi

end Pivot
#print axioms box_finite
#print axioms Pivot.box_count
end Cyclic.U3.Short
end
