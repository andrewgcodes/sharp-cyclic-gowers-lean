import SharpDenomGaugeProjection

/-! Lift the rational radical conditions to the real passive coordinates.
It suffices to verify each equation on rational vectors. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


open LinearMap (BilinForm)

theorem bilinear_vanish {m : ℕ} {T : Submodule ℚ (VecQ m)}
    (F : BilinForm ℚ (VecQ m)) (L : BilinForm ℝ (Vec m))
    (hL : ∀ x y, (F x y:ℝ) = L (realQ x) (realQ y))
    (h : ∀ x ∈ T, ∀ y, F x y = 0) :
    ∀ x ∈ realSpace T, ∀ y, L x y = 0 := by
  have he : realSpace T ≤ LinearMap.ker L := by
    apply realSpace_le
    intro x hx
    have ht : realSpace (⊤ : Submodule ℚ (VecQ m)) ≤ (L (realQ x)).ker := by
      apply realSpace_le
      intro y _
      rw [LinearMap.mem_ker,← hL,h _ hx,Rat.cast_zero]
    rw [realSpace_top] at ht
    exact LinearMap.mem_ker.mpr (LinearMap.ext (fun y =>
      LinearMap.mem_ker.mp (ht Submodule.mem_top)))
  exact fun x hx y => DFunLike.congr_fun (LinearMap.mem_ker.mp (he hx)) y

def labelForm (l : LabelQ G) : BilinForm ℝ (Horiz G) :=
  let L : Middle G →ₗ[ℝ] ℝ :=
    { toFun := fun x => realQ l ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  (LinearMap.llcomp ℝ (Horiz G) (Middle G) ℝ L).comp (Blinear G)

theorem labelForm_apply (l : LabelQ G) (a b : Horiz G) :
    labelForm G l a b = realQ l ⬝ᵥ B G a b := by rw [← Blinear_apply]; rfl

variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℚ (VecQ (count G 1))}

theorem radical_of_rat (hw : (Mrat G χ).range ≤ W) (ht : T ≤ (Mrat G χ).ker)
    (hb : ∀ x ∈ T, ∀ l ∈ W, ∀ y, form G l x y = 0) :
    Radical G χ W (realSpace T) := by
  refine ⟨hw,(realSpace_mono ht).trans_eq (kernel_realSpace G χ),?_⟩
  intro z hz l hl h
  have he (x y) : (form G l x y : ℝ) = labelForm G l (realQ x) (realQ y) := by
    rw [labelForm_apply,form_real]
  have h₁ := bilinear_vanish _ _ he (T := T) (fun x hx => hb x hx l hl) z hz h
  rw [labelForm_apply] at h₁
  rw [C_skew G h z,dotProduct_neg,h₁,neg_zero]

theorem obstruction_zero (l₀ : MidFreq G)
    (hf : ∀ x ∈ T, ∀ y, obstructionRat G χ l₀ x y = 0) :
    ∀ z ∈ realSpace T, ∀ y, obstruction G χ l₀ y z = 0 := by
  intro z hz y
  rw [obstruction_skew, bilinear_vanish _ _ (obstructionRat_real G χ l₀) hf z hz y,neg_zero]

theorem full_correction_zero (h : Radical G χ W (realSpace T)) (l₀ : MidFreq G)
    (hf : ∀ x ∈ T, ∀ y, obstructionRat G χ l₀ x y = 0) :
    ∀ z ∈ realSpace T, ∀ y, pairing l₀ (B G y z) + R G χ y z = 0 := by
  intro z hz y
  rw [← obstruction_radical G χ l₀ h hz]
  exact obstruction_zero G χ l₀ hf z hz y

#print axioms radical_of_rat
#print axioms obstruction_zero
#print axioms full_correction_zero
end Cyclic.Sharp.Vertical
end
