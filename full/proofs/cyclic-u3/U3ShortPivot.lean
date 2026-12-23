import U3ShortDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A shortest vector with a positive maximal coordinate. The integral
projection kills this vector and the selected coordinate. Centering
lifts in that coordinate identifies the kernel without a primitivity
assumption and gives a lower bound for the projected minimum. -/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
set_option autoImplicit false

variable {ι : Type} {Λ : Submodule ℤ (ι → ℤ)}

/-- An ambient coordinate bound, also used for the real rescaling of
the box in the induction. -/
def Inside (R : ℝ) (x : ι → ℤ) : Prop := ∀ j, |(x j : ℝ)| ≤ R

def Lower (Λ : Submodule ℤ (ι → ℤ)) (l : ℝ) : Prop :=
  ∀ x : Λ, x ≠ 0 → ∃ j, l ≤ |(x.val j : ℝ)|

structure Pivot (Λ : Submodule ℤ (ι → ℤ)) where
  e : ι
  v : Λ
  len : ℕ
  pos : 0 < len
  entry : v.val e = (len : ℤ)
  upper : Inside len v.val
  lower : Lower Λ len

lemma natAbs_real (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem shortest [Fintype ι] (h : ∃ x : Λ, x ≠ 0) : Nonempty (Pivot Λ) := by
  classical
  let size (x : Λ) := univ.sup (fun i => (x.val i).natAbs)
  have ex : ∃ n : ℕ, ∃ x : Λ, x ≠ 0 ∧ size x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨size x,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  have hp : 0 < size x := by
    by_contra! hle
    apply hx
    apply Subtype.ext
    funext i
    have hi : (x.val i).natAbs ≤ size x :=
      le_sup (f := fun j => (x.val j).natAbs) (mem_univ i)
    change x.val i = 0
    omega
  have hι : Nonempty ι := by
    by_contra! hempty
    exact hx (Subtype.ext (funext fun i => isEmptyElim i))
  have attain (y : Λ) : ∃ e, (y.val e).natAbs = size y := by
    obtain ⟨e,_,hm⟩ := exists_max_image univ (fun j => (y.val j).natAbs) univ_nonempty
    exact ⟨e,le_antisymm (le_sup (f := fun j => (y.val j).natAbs) (mem_univ _))
      (Finset.sup_le hm)⟩
  have hl : Lower Λ (size x) := by
    intro y hy
    obtain ⟨i,hi⟩ := attain y
    refine ⟨i,?_⟩
    rw [← natAbs_real,hi,he]
    exact Nat.cast_le.mpr (Nat.find_min' ex ⟨y,hy,rfl⟩)
  have hu : Inside (size x) x.val := by
    intro i
    rw [← natAbs_real]
    exact Nat.cast_le.mpr (le_sup (f := fun j => (x.val j).natAbs) (mem_univ _))
  obtain ⟨e,hee⟩ := attain x
  by_cases hpos : 0 ≤ x.val e
  · exact ⟨⟨e,x,size x,hp,by omega,hu,hl⟩⟩
  · refine ⟨⟨e,-x,size x,hp,?_,?_,hl⟩⟩
    · change -x.val e = _
      omega
    · intro i
      change |((-x.val i : ℤ) : ℝ)| ≤ _
      rw [Int.cast_neg,abs_neg]
      exact hu i

namespace Pivot
variable (p : Pivot Λ)

lemma posR : 0 < (p.len : ℝ) := Nat.cast_pos.mpr p.pos

def proj : Λ →ₗ[ℤ] (ι → ℤ) where
  toFun x := fun i => (p.len : ℤ)*x.val i - x.val p.e*p.v.val i
  map_add' := by
    intro x y
    funext i
    simp only [Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    funext i
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def image : Submodule ℤ (ι → ℤ) := p.proj.range

def project : Λ →ₗ[ℤ] p.image := p.proj.rangeRestrict

theorem project_onto (y : p.image) : ∃ x, p.project x = y := by
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

theorem project_apply (x : Λ) (i : ι) :
    (p.project x).val i = (p.len : ℤ)*x.val i - x.val p.e*p.v.val i := rfl

theorem project_real (x : Λ) (i : ι) :
    ((p.project x).val i : ℝ) = (p.len:ℝ)*x.val i - (x.val p.e:ℝ)*p.v.val i := by
  rw [p.project_apply,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast]

theorem kill : p.project p.v = 0 := by
  apply Subtype.ext
  funext i
  rw [p.project_apply,p.entry,sub_self]
  rfl

theorem project_bound {R : ℝ} {x : Λ} (hx : Inside R x.val) :
    Inside (2 * p.len * R) (p.project x).val := by
  intro i
  rw [p.project_real]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos p.posR]
  have h₁ := mul_le_mul_of_nonneg_left (hx i) p.posR.le
  have h₂ := mul_le_mul (hx p.e) (p.upper i) (abs_nonneg _) ((abs_nonneg _).trans (hx p.e))
  linarith only [h₁,h₂]

def shift (x : Λ) : ℤ := (x.val p.e).bdiv p.len

def center (x : Λ) : Λ := x - p.shift x • p.v

theorem project_center (x : Λ) : p.project (p.center x) = p.project x := by
  rw [center,map_sub,map_smul,p.kill,smul_zero,sub_zero]

theorem center_entry (x : Λ) : |((p.center x).val p.e : ℝ)| ≤ (p.len : ℝ)/2 := by
  have he : (p.center x).val p.e = (x.val p.e).bmod p.len := by
    rw [center, Submodule.coe_sub, Pi.sub_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,p.entry,Int.bmod_eq_self_sub_bdiv_mul]
    rfl
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Int.cast_abs]
  have h₁ := Int.bmod_le (x := x.val p.e) p.pos
  have h₂ := Int.le_bmod (x := x.val p.e) p.pos
  have h : |(x.val p.e).bmod p.len| * 2 ≤ (p.len : ℤ) := by
    rw [← abs_of_nonneg (by decide : (0:ℤ) ≤ 2),← abs_mul,abs_le]
    omega
  exact_mod_cast h

theorem center_estimate {x : Λ} (h : |(x.val p.e : ℝ)| ≤ (p.len : ℝ)/2) (i : ι) :
    (p.len : ℝ) * |(x.val i : ℝ)| ≤ |((p.project x).val i : ℝ)| + (p.len : ℝ)^2/2 := by
  have he : (p.len:ℝ) * (x.val i : ℝ) = ((p.project x).val i : ℝ) + (x.val p.e:ℝ)*p.v.val i := by
    rw [p.project_real]; ring
  rw [← abs_of_pos p.posR, ← abs_mul, he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos p.posR]
  exact add_le_add le_rfl ((mul_le_mul h (p.upper i) (abs_nonneg _) (by positivity)).trans_eq
    (by ring))

theorem small_projection {x : Λ} (h : |(x.val p.e : ℝ)| ≤ (p.len : ℝ)/2) (hx : x ≠ 0) :
    ∃ i, (p.len : ℝ)^2 / 2 ≤ |((p.project x).val i : ℝ)| := by
  obtain ⟨i,hi⟩ := p.lower x hx
  refine ⟨i,?_⟩
  have h₀ := mul_le_mul_of_nonneg_left hi p.posR.le
  linarith only [h₀, p.center_estimate h i]

theorem image_lower : Lower p.image ((p.len : ℝ)^2/2) := by
  intro y hy
  obtain ⟨x,rfl⟩ := p.project_onto y
  have hx : p.center x ≠ 0 := by
    intro hz
    exact hy (by rw [← p.project_center x,hz,map_zero])
  obtain ⟨i,hi⟩ := p.small_projection (p.center_entry x) hx
  rw [p.project_center] at hi
  exact ⟨i,hi⟩

theorem kernel (x : Λ) (hx : p.project x = 0) : ∃ c : ℤ, x = c • p.v := by
  refine ⟨p.shift x,sub_eq_zero.mp ?_⟩
  change p.center x = 0
  by_contra h
  obtain ⟨i,hi⟩ := p.small_projection (p.center_entry x) h
  rw [p.project_center,hx,Submodule.coe_zero,Pi.zero_apply,Int.cast_zero,abs_zero] at hi
  have hp := p.posR
  exact (by positivity : (0:ℝ) < (p.len : ℝ)^2/2).not_ge hi

end Pivot

#print axioms shortest
#print axioms Pivot.image_lower
#print axioms Pivot.kernel
end Cyclic.U3.Short
end
