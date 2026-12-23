import SharpControlModeHorizontal
import SharpDenomGaugeProjection

/-! Recover the rational passive matrices by testing the alternating
forms on the chosen passive lifts. Only their restrictions to ker M
enter the non-top rank budget. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d k : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)
  {Tf : Submodule ℚ (VecQ (count G 1))} (P : PassiveProjection G χ Tf k)

def col (i : Fin k) : (Mrat G χ).ker :=
  ⟨(P.unit G χ i).choose,(P.unit G χ i).choose_spec.1⟩

lemma col_eq (i : Fin k) : realQ (col G χ P i).val = P.lift (axis i 1) :=
  (P.unit G χ i).choose_spec.2.symm

def ratAlt : Row G W → LinearMap.BilinForm ℚ (VecQ (count G 1))
  | none => obstructionRat G χ l₀
  | some i => form G (β i).val

lemma ratAlt_real (i : Row G W) (x y : VecQ (count G 1)) :
    (ratAlt G χ l₀ β i x y : ℝ) = alt G χ l₀ β i (realQ x) (realQ y) := by
  cases i with
  | none => exact obstructionRat_real _ _ _ _ _
  | some i => rw [ratAlt,form_real,alt_basis];rfl

def matrix (i : Row G W) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun j l => ratAlt G χ l₀ β i (col G χ P j) (col G χ P l) / 2

lemma matrix_real (i : Row G W) (j l : Fin k) :
    (matrix G χ l₀ β P i j l : ℝ) =
      alt G χ l₀ β i (P.lift (axis j 1)) (P.lift (axis l 1)) / 2 := by
  rw [matrix,Matrix.of_apply,Rat.cast_div,ratAlt_real,col_eq,col_eq,Rat.cast_ofNat]

theorem compatible :
    Nil.Compatible (Mrat G χ).ker (form G) β (col G χ P) (matrix G χ l₀ β P) := by
  intro i j l
  apply Rat.cast_injective (α := ℝ)
  rw [Matrix.sub_apply,Matrix.transpose_apply,Rat.cast_sub,matrix_real,matrix_real,
    alt_skew G χ l₀ β _ (P.lift (axis l 1)),form_real,col_eq,col_eq,alt_basis]
  change testRow _ _ / 2 - -testRow _ _ / 2 = testRow _ _
  ring

lemma matrix_eval (i : Row G W) (x y : Vec k) :
    Sparse.rationalBil (matrix G χ l₀ β P i) x y =
      alt G χ l₀ β i (P.lift x) (P.lift y) / 2 := by
  conv_rhs => rw [← unit_expansion x,← unit_expansion y]
  simp only [Sparse.rationalBil,matrix_real,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_sum,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma alt_radical (h : Radical G χ W (realSpace Tf))
    (ho : ∀ z ∈ realSpace Tf, ∀ x, obstruction G χ l₀ x z = 0)
    (i : Row G W) {z : Horiz G} (hz : z ∈ realSpace Tf) (x : Horiz G) :
    alt G χ l₀ β i x z = 0 := by
  cases i with
  | none => exact ho _ hz x
  | some i =>
    rw [alt_basis]
    exact h.vanish _ hz _ (β i).property x

lemma alt_factors (h : Radical G χ W (realSpace Tf))
    (ho : ∀ z ∈ realSpace Tf, ∀ x, obstruction G χ l₀ x z = 0)
    (i : Row G W) {x y : Horiz G} (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    alt G χ l₀ β i x y = alt G χ l₀ β i (P.lift (P.pr x)) (P.lift (P.pr y)) := by
  have he (a : Horiz G) {b : Horiz G} (hb : b ∈ kernel G χ) :
      alt G χ l₀ β i a b = alt G χ l₀ β i a (P.lift (P.pr b)) := by
    have hh := alt_radical G χ l₀ β h ho i (P.residual b hb) a
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hh)
  rw [he x hy,alt_skew G χ l₀ β i x,he _ hx,← alt_skew]

theorem passive_law (U : Split (M G χ)) (h : Radical G χ W (realSpace Tf))
    (ho : ∀ z ∈ realSpace Tf, ∀ x, obstruction G χ l₀ x z = 0)
    {g b : Vec d} (hg : part G 1 g ∈ kernel G χ) (hb : part G 1 b ∈ kernel G χ) (i : Row G W) :
    center G χ l₀ β (G.mul g b) i =
      center G χ l₀ β g i + center G χ l₀ β b i +
        Sparse.rationalBil (matrix G χ l₀ β P i) (passive G χ U P (part G 1 g))
          (passive G χ U P (part G 1 b)) := by
  rw [center_mul G χ l₀ β hg hb,passive_eq G χ U P hg,passive_eq G χ U P hb,
    matrix_eval,alt_factors G χ l₀ β P h ho i hg hb]

#print axioms compatible
#print axioms matrix_eval
#print axioms passive_law
end Cyclic.Sharp.Vertical.SparseChart
