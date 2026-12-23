import SharpShortEscapeDefs

/-! Three hits force an integral alternating pairing of their two
fractional differences. A nonzero row can always be found: if every
difference is in the radical, a fixed row vanishes on every difference. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Escape
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}
variable {B : LinearMap.BilinForm ℝ (Vec d)} {a : Vec d} {c b : ℝ}

lemma split (a : Vec d) (u : ℝ) : frac a u + whole a u = u • a :=
  funext fun _ => Int.fract_add_floor _

lemma whole_integral (a : Vec d) (u : ℝ) : Coord.integral (whole a u) :=
  fun _ => ⟨_,rfl⟩

lemma frac_diff (a : Vec d) (s t : ℝ) : ‖frac a s - frac a t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
  have h₁ : frac a s i ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h₂ : frac a t i ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

lemma split_diff (a : Vec d) (s t : ℤ) :
    ((s-t:ℤ):ℝ) • a = (frac a s - frac a t) + (whole a s - whole a t) := by
  rw [Int.cast_sub,sub_smul,← split,← split]
  abel

lemma hit_diff {s t : ℤ} (hs : Obstruction B a c b s) (ht : Obstruction B a c b t) :
    ∃ n : ℤ, ((s-t:ℤ):ℝ)*b - B (frac a s - frac a t) a - B a (whole a s - whole a t) = n := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u-v,?_⟩
  rw [Int.cast_sub,Int.cast_sub,← hu,← hv,map_sub,LinearMap.sub_apply,map_sub]
  ring

lemma skew_identity (B : LinearMap.BilinForm ℝ (Vec d)) {s t b : ℝ}
    {x y u v a : Vec d} (hs : s • a = x+u) (ht : t • a = y+v) :
    B x y - B y x =
      s*(t*b - B y a - B a v) - t*(s*b - B x a - B a u) + B u v - B v u := by
  have h₁ : s * B y a = B y x + B y u := by rw [← map_add,← hs,map_smul,smul_eq_mul]
  have h₂ : s * B a v = B x v + B u v := by
    rw [← LinearMap.add_apply,← map_add,← hs,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have h₃ : t * B x a = B x y + B x v := by rw [← map_add,← ht,map_smul,smul_eq_mul]
  have h₄ : t * B a u = B y u + B v u := by
    rw [← LinearMap.add_apply,← map_add,← ht,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [mul_sub,h₁,h₂,h₃,h₄]
  ring

def row (B : LinearMap.BilinForm ℝ (Vec d)) (x : Vec d) : Vec d :=
  fun i => (B x - B.flip x) (Pi.basisFun ℝ (Fin d) i)

lemma row_apply (B : LinearMap.BilinForm ℝ (Vec d)) (x y : Vec d) :
    row B x ⬝ᵥ y = B x y - B y x := by
  let L := B x - B.flip x
  have he := congrArg L ((Pi.basisFun ℝ (Fin d)).sum_repr y)
  rw [map_sum] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  rw [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm]
  rfl

lemma row_continuous (B : LinearMap.BilinForm ℝ (Vec d)) : Continuous (row B) := by
  apply continuous_pi
  intro i
  let v := Pi.basisFun ℝ (Fin d) i
  exact (B.flip v).continuous_of_finiteDimensional.sub (B v).continuous_of_finiteDimensional

theorem skew_integer
    (hB : ∀ x y, Coord.integral x → Coord.integral y → ∃ m : ℤ, B x y = m)
    {s t r : ℤ} (hs : Obstruction B a c b s) (ht : Obstruction B a c b t)
    (hr : Obstruction B a c b r) :
    ∃ m : ℤ, row B (frac a s - frac a r) ⬝ᵥ (frac a t - frac a r) = m := by
  obtain ⟨u,hu⟩ := hit_diff hs hr
  obtain ⟨v,hv⟩ := hit_diff ht hr
  have hE (z : ℤ) := (whole_integral a z).sub (whole_integral a r)
  obtain ⟨m,hm⟩ := hB _ _ (hE s) (hE t)
  obtain ⟨l,hl⟩ := hB _ _ (hE t) (hE s)
  refine ⟨(s-r)*v-(t-r)*u + m - l,?_⟩
  rw [row_apply,skew_identity B (b := b) (split_diff a s r) (split_diff a t r),hu,hv,hm,hl]
  push_cast
  rfl

theorem row_exists (B : LinearMap.BilinForm ℝ (Vec d))
    (hne : ∃ x y, B x y ≠ B y x) :
    ∃ R : ℝ, ∀ (D : Set (Vec d)), (∀ x ∈ D, ‖x‖ ≤ 1) →
      (∀ x ∈ D, ∀ y ∈ D, ∃ m : ℤ, row B x ⬝ᵥ y = m) →
      ∃ q : Vec d, q ≠ 0 ∧ ‖q‖ ≤ R ∧ ∀ y ∈ D, ∃ m : ℤ, q ⬝ᵥ y = m := by
  obtain ⟨x,y,hxy⟩ := hne
  have hx : row B x ≠ 0 := by
    intro h
    exact hxy (sub_eq_zero.mp (by rw [← row_apply,h,zero_dotProduct]))
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    (row_continuous B).continuousOn
  refine ⟨max ‖row B x‖ R,?_⟩
  intro D hd hi
  by_cases h : ∃ z ∈ D, row B z ≠ 0
  · obtain ⟨z,hz,hh⟩ := h
    exact ⟨row B z,hh,(hR z (by rw [Metric.mem_closedBall,dist_zero_right]; exact hd z hz)).trans
      (le_max_right _ _),hi z hz⟩
  push Not at h
  refine ⟨row B x,hx,le_max_left _ _,?_⟩
  intro z hz
  exact ⟨0,by rw [row_apply,← neg_sub,← row_apply,h z hz,zero_dotProduct,neg_zero,Int.cast_zero]⟩

#print axioms skew_integer
#print axioms row_exists
end Cyclic.Sharp.Balance.Escape
end
