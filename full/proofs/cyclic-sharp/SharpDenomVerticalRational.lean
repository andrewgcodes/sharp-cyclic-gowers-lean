import SharpDenomVerticalTensor

/-! The rational horizontal map and the alternating forms indexed by
weight-two labels. On the rational kernel the forms annihilate the
entire image of the action, not merely its integral columns. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open scoped Matrix
open LinearMap (BilinForm)

def form : VecQ (count G 2) →ₗ[ℚ] BilinForm ℚ (VecQ (count G 1)) where
  toFun l := LinearMap.mk₂ ℚ (fun x y => l ⬝ᵥ Brat G x y)
    (by intro x y z; rw [map_add,LinearMap.add_apply,dotProduct_add])
    (by intro c x y; rw [map_smul,LinearMap.smul_apply,dotProduct_smul])
    (by intro x y z; rw [map_add,dotProduct_add])
    (by intro c x y; rw [map_smul,dotProduct_smul])
  map_add' l m := by ext x y; exact add_dotProduct l m _
  map_smul' c l := by ext x y; exact smul_dotProduct c l _

theorem form_apply (l : VecQ (count G 2)) (a b : VecQ (count G 1)) :
    form G l a b = l ⬝ᵥ Brat G a b := rfl

theorem form_alt (l : VecQ (count G 2)) : (form G l).IsAlt := by
  intro a
  rw [form_apply,Brat,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.flip_apply,
    sub_self,dotProduct_zero]

theorem form_real (l : VecQ (count G 2)) (a b : VecQ (count G 1)) :
    (form G l a b : ℝ) = realQ l ⬝ᵥ B G (realQ a) (realQ b) := by
  rw [← Brat_real,form_apply]
  simp only [dotProduct,realQ,Rat.cast_sum,Rat.cast_mul]

variable (χ : Z (count G 3))

def Mrat : VecQ (count G 1) →ₗ[ℚ] VecQ (count G 2) :=
  ((M G χ).map (fun x => (x:ℚ))).mulVecLin

theorem Mrat_real (n : VecQ (count G 1)) :
    realQ (Mrat G χ n) = (M G χ).map (fun x => (x:ℝ)) *ᵥ realQ n := by
  funext j
  simp only [realQ,Mrat,Matrix.mulVecLin_apply,Matrix.mulVec_apply,dotProduct,
    Matrix.row_apply,Matrix.map_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

theorem realQ_kernel (a : VecQ (count G 1)) :
    realQ a ∈ kernel G χ ↔ a ∈ (Mrat G χ).ker := by
  rw [kernel_eq,LinearMap.mem_ker,Matrix.mulVecLin_apply,← Mrat_real,LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun j => Rat.cast_eq_zero.mp
      (show ((Mrat G χ a j):ℝ) = 0 from congrFun h j)
  · intro h
    rw [h]
    ext i
    simp [realQ]

theorem Mrat_rank :
    Module.finrank ℚ (Mrat G χ).range = (M G χ).rank := Ext.rank_rat (M G χ)

theorem Mrat_codim :
    Module.finrank ℚ (VecQ (count G 1) ⧸ (Mrat G χ).ker) = (M G χ).rank :=
  (Mrat G χ).quotKerEquivRange.finrank_eq.trans (Mrat_rank G χ)

theorem form_kernel (n : VecQ (count G 1)) {x y : VecQ (count G 1)}
    (hx : x ∈ (Mrat G χ).ker) (hy : y ∈ (Mrat G χ).ker) :
    form G (Mrat G χ n) x y = 0 := by
  apply Rat.cast_eq_zero (α := ℝ) |>.mp
  rw [form_real,Mrat_real,M_pair_real]
  exact jacobi_kernel G χ _ ((realQ_kernel G χ x).mpr hx) ((realQ_kernel G χ y).mpr hy)

theorem image_vanish (n : VecQ (count G 1)) :
    (form G (Mrat G χ n)).restrict (Mrat G χ).ker = 0 := by
  ext x y
  exact form_kernel G χ n x.property y.property

theorem coset_invariance (l n) :
    (form G (l + Mrat G χ n)).restrict (Mrat G χ).ker =
      (form G l).restrict (Mrat G χ).ker := by
  ext x y
  change form G (l + Mrat G χ n) x.val y.val = form G l x.val y.val
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,
    form_kernel G χ n x.property y.property,add_zero]

#print axioms form_alt
#print axioms realQ_kernel
#print axioms Mrat_codim
#print axioms image_vanish
#print axioms coset_invariance
end Cyclic.Sharp.Vertical
end
