import SharpDenomGaugeProjectionDefs

/-! Rational form underlying the remaining obstruction. On the radical
its full kernel kills the complete central correction, even against
active first arguments. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


open LinearMap (BilinForm)

theorem realQ_add {m : ℕ} (x y : VecQ m) : realQ (x+y) = realQ x+realQ y := by
  ext i
  simp [realQ]

theorem realQ_smul {m : ℕ} (c : ℚ) (x : VecQ m) :
    realQ (c • x) = (c:ℝ) • realQ x := by
  ext i
  simp [realQ]

theorem realQ_rat {m : ℕ} (x : Z m) : realQ (rat x) = realZ x := by
  ext i
  simp [realQ,rat,realZ]

theorem evenA_rational (x y : VecQ (count G 1)) :
    ∃ a : ℚ, evenA G χ (realQ x) (realQ y) = (a:ℝ) := by
  have h (z : VecQ (count G 1)) (i) : ∃ a : ℚ, realQ z i = (a:ℝ) := ⟨_,rfl⟩
  have hn (z : VecQ (count G 1)) (i) : ∃ a : ℚ, (-realQ z) i = (a:ℝ) :=
    ⟨-z i,by simp [realQ]⟩
  obtain ⟨a,ha⟩ := H_rational G χ (h x) (h y)
  obtain ⟨b,hb⟩ := H_rational G χ (hn x) (hn y)
  obtain ⟨c,hc⟩ := H_rational G χ (h y) (h x)
  obtain ⟨d,hd⟩ := H_rational G χ (hn y) (hn x)
  refine ⟨(a+b)/2 - (c+d)/2,?_⟩
  change H₂form G χ (realQ x) (realQ y) - H₂form G χ (realQ y) (realQ x) = _
  simp [H₂form_apply,H₂,ha,hb,hc,hd]

variable (l₀ : MidFreq G)

theorem obstruction_rational (x y : VecQ (count G 1)) :
    ∃ a : ℚ, obstruction G χ l₀ (realQ x) (realQ y) = (a:ℝ) := by
  obtain ⟨a,ha⟩ := evenA_rational G χ x y
  refine ⟨form G (rat l₀) x y + a,?_⟩
  rw [Rat.cast_add,form_real,realQ_rat,obstruction_apply,ha]
  rfl

def obstructionRat : BilinForm ℚ (VecQ (count G 1)) :=
  let f := fun x y => (obstruction_rational G χ l₀ x y).choose
  have he (x y) : (f x y : ℝ) = obstruction G χ l₀ (realQ x) (realQ y) :=
    (obstruction_rational G χ l₀ x y).choose_spec.symm
  LinearMap.mk₂ ℚ f
    (by intro x y z; apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_add,he,he,he,realQ_add,map_add,LinearMap.add_apply])
    (by intro c x y; apply Rat.cast_injective (α := ℝ)
        rw [smul_eq_mul,Rat.cast_mul,he,he,realQ_smul,map_smul,LinearMap.smul_apply,smul_eq_mul])
    (by intro x y z; apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_add,he,he,he,realQ_add,map_add])
    (by intro c x y; apply Rat.cast_injective (α := ℝ)
        rw [smul_eq_mul,Rat.cast_mul,he,he,realQ_smul,map_smul,smul_eq_mul])

theorem obstructionRat_real (x y : VecQ (count G 1)) :
    (obstructionRat G χ l₀ x y : ℝ) = obstruction G χ l₀ (realQ x) (realQ y) :=
  (obstruction_rational G χ l₀ x y).choose_spec.symm

theorem obstructionRat_alt : (obstructionRat G χ l₀).IsAlt := by
  intro x
  apply (Rat.cast_eq_zero (α := ℝ)).mp
  rw [obstructionRat_real]
  linarith only [obstruction_skew G χ l₀ (realQ x) (realQ x)]

theorem obstruction_radical {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}
    (h : Radical G χ W T) {z : Horiz G} (hz : z ∈ T) (x : Horiz G) :
    obstruction G χ l₀ x z = pairing l₀ (B G x z) + R G χ x z := by
  rw [obstruction_apply,R_even G χ h hz]

#print axioms obstructionRat_real
#print axioms obstructionRat_alt
end Cyclic.Sharp.Vertical
end
