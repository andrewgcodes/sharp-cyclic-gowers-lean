import OrdersDenomQuotProjection
import CoordResolutionGroup

/-! Descend an arbitrary logarithmic group law to the selected
quotient axes. The upper-triangular support of the projection
preserves the rational weighted degree of every cross term. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

def LogGroup.Respects (D : LogGroup d) (W : Submodule ℚ (VecQ d)) :=
  ∀ x x' y y' : Vec d, x-x' ∈ realSpace W → y-y' ∈ realSpace W →
    D.mul x y - D.mul x' y' ∈ realSpace W

namespace QuotBasis
variable {W : Submodule ℚ (VecQ d)} (P : QuotBasis W e)

variable (D : LogGroup d)

def weight : Fin e → ℕ := fun j => D.w (P.key j)

theorem lift_level (n : ℕ) (x : Vec e) (h : ∀ j, P.weight D j < n → x j = 0) :
    D.level n (P.lift x) := by
  intro i hi
  by_cases he : i ∈ Set.range P.key
  · obtain ⟨j,rfl⟩ := he
    rw [P.lift_key]
    exact h j hi
  exact P.lift_off x he

theorem proj_level (n : ℕ) (x : Vec d) (h : D.level n x) :
    ∀ j, P.weight D j < n → P.proj x j = 0 := by
  intro j hj
  rw [P.proj_apply]
  apply sum_eq_zero
  intro i _
  rcases le_or_gt i (P.key j) with hi|hi
  · rw [h i ((D.sorted hi).trans_lt hj),mul_zero]
  rw [P.tri j i hi,Rat.cast_zero,zero_mul]

theorem lift_cross {n : ℕ} {f : Vec d → Vec d → ℝ} (h : Cross D.w n f) :
    Cross (P.weight D) n (fun x y => f (P.lift x) (P.lift y)) := by
  induction h with
  | zero => exact .zero
  | pair i j =>
    by_cases hi : i ∈ Set.range P.key
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : j ∈ Set.range P.key
      · obtain ⟨b,rfl⟩ := hj
        simp only [lift_key]
        exact .pair a b
      simp only [lift_off P _ hj,mul_zero]
      exact .zero
    simp only [lift_off P _ hi,zero_mul]
    exact .zero
  | left i _ ih =>
    by_cases hi : i ∈ Set.range P.key
    · obtain ⟨a,rfl⟩ := hi
      simp only [lift_key]
      exact .left a ih
    simp only [lift_off P _ hi,zero_mul]
    exact .zero
  | right i _ ih =>
    by_cases hi : i ∈ Set.range P.key
    · obtain ⟨a,rfl⟩ := hi
      simp only [lift_key]
      exact .right a ih
    simp only [lift_off P _ hi,zero_mul]
    exact .zero
  | scale q _ ih => exact .scale q ih
  | add _ _ ih ig => exact .add ih ig
  | mono h _ ih => exact .mono h ih

def down (x y : Vec e) := P.proj (D.mul (P.lift x) (P.lift y))

theorem law (j : Fin e) :
    Cross (P.weight D) (P.weight D j) (fun x y => P.down D x y j - (x j+y j)) := by
  have he (x y : Vec e) : P.down D x y j - (x j+y j) =
      P.proj (D.mul (P.lift x) (P.lift y) - (P.lift x + P.lift y)) j := by
    rw [map_sub,map_add,proj_lift,proj_lift,Pi.sub_apply,Pi.add_apply,down]
  simp_rw [he,P.proj_apply,Pi.sub_apply,Pi.add_apply]
  refine Cyclic.Coord.Cross.sum fun i => ?_
  rcases le_or_gt i (P.key j) with hi|hi
  · exact .mono (D.sorted hi) (.scale _ (P.lift_cross D (D.law i)))
  simp only [P.tri j i hi,Rat.cast_zero,zero_mul]
  exact .zero

theorem down_line (x : Vec e) (s t : ℝ) :
    P.down D (s • x) (t • x) = (s+t) • x := by
  rw [down,map_smul,map_smul,D.line,map_smul,proj_lift]

variable (h : D.Respects W)

include h in
theorem projected (x y : Vec d) : P.proj (D.mul x y) = P.down D (P.proj x) (P.proj y) := by
  rw [down,proj_eq]
  exact h _ _ _ _ ((P.proj_eq _ _).mp (P.proj_lift _).symm)
    ((P.proj_eq _ _).mp (P.proj_lift _).symm)

include h in
theorem down_assoc (x y z : Vec e) :
    P.down D (P.down D x y) z = P.down D x (P.down D y z) := by
  have he := congrArg P.proj (D.assoc (P.lift x) (P.lift y) (P.lift z))
  simpa only [projected P D h,proj_lift] using he

def quotient (h : D.Respects W) : LogGroup e where
  step := D.step
  w := P.weight D
  positive j := D.positive (P.key j)
  degree j := D.degree (P.key j)
  sorted := D.sorted.comp P.key.monotone
  mul := P.down D
  assoc := P.down_assoc D h
  line := P.down_line D
  law := P.law D

theorem quotient_level (n : ℕ) (x : Vec d) (hx : D.level n x) :
    (P.quotient D h).level n (P.proj x) := P.proj_level D n x hx

theorem level_lift (n : ℕ) (x : Vec e) (hx : (P.quotient D h).level n x) :
    D.level n (P.lift x) := P.lift_level D n x hx

theorem map_lat {L : Set (Vec d)} (hl : Lat D L) :
    Lat (P.quotient D h) (P.proj '' L) where
  mul := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hl.mul hx hy,P.projected D h x y⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hl.neg hx,map_neg _ _⟩
  zero := ⟨_,hl.zero,map_zero _⟩
  denom := by
    obtain ⟨q,hq,hx⟩ := hl.denom
    obtain ⟨r,hr,hp⟩ := P.proj_denom
    refine ⟨r*q,Nat.mul_pos hr hq,?_⟩
    rintro _ ⟨x,hxl,rfl⟩
    rw [Nat.cast_mul,mul_smul,← map_smul]
    exact hp _ (hx x hxl)
  axes j := by
    obtain ⟨q,hq,ha⟩ := hl.axes (P.key j)
    exact ⟨q,hq,_,ha,P.proj_axis _ _⟩

#print axioms quotient
#print axioms map_lat
end QuotBasis
end Cyclic.Orders.Nil
end
