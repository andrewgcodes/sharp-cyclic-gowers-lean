import SharpControlModeLift

/-! Multiplication on the passive subgroup in the corrected central
coordinates. Its cross term is exactly half an alternating form. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)

def alt : Row G W → LinearMap.BilinForm ℝ (Horiz G)
  | none => obstruction G χ l₀
  | some i => (LinearMap.llcomp ℝ (Horiz G) (Middle G) ℝ
      (testRow (β i).val)).comp (Blinear G)

lemma alt_basis (i : Fin (finrank ℚ W)) (x y : Horiz G) :
    alt G χ l₀ β (some i) x y = testRow (β i).val (B G x y) := by
  rw [← Blinear_apply];rfl

lemma alt_skew (i : Row G W) (x y : Horiz G) :
    alt G χ l₀ β i x y = -alt G χ l₀ β i y x := by
  cases i with
  | none => exact obstruction_skew _ _ _ _ _
  | some i => rw [alt_basis,alt_basis,C_skew G x y,map_neg]

lemma second_mul (g h : Vec d) :
    part G 2 (G.mul g h) = part G 2 g + part G 2 h + C G (part G 1 g) (part G 1 h) := by
  conv_lhs => rw [← point_parts G g,← point_parts G h,mul_point,part_two]

lemma third_mul (g h : Vec d) :
    part G 3 (G.mul g h) = part G 3 g + part G 3 h + F G (part G 1 g) (part G 1 h) -
      D G (part G 1 h) (part G 2 g) := by
  conv_lhs => rw [← point_parts G g,← point_parts G h,mul_point,part_three]

lemma middle_mul (g h : Vec d) :
    middle G (G.mul g h) = middle G g + middle G h +
      (2:ℝ)⁻¹ • B G (part G 1 g) (part G 1 h) := by
  simp only [middle,second_mul,first_mul,C_add_left,C_add_right,B]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem center_mul {g h : Vec d} (hg : part G 1 g ∈ kernel G χ)
    (hh : part G 1 h ∈ kernel G χ) (i : Row G W) :
    center G χ l₀ β (G.mul g h) i = center G χ l₀ β g i + center G χ l₀ β h i +
      alt G χ l₀ β i (part G 1 g) (part G 1 h) / 2 := by
  cases i with
  | some j =>
    rw [center,center,center,alt_basis,middle_mul,map_add,map_add,map_smul,smul_eq_mul,
      div_eq_inv_mul]
  | none =>
    have he := H_decompose G χ hg hh
    have ho := obstruction_apply G χ l₀ (part G 1 g) (part G 1 h)
    rw [evenA_eq G χ hg hh] at ho
    simp only [center,alt,middle_mul,first_mul,third_mul,map_add,map_smul,map_sub,
      smul_eq_mul,(mem_kernel G χ _).mp hh,ho]
    unfold H at he
    linarith only [he]

lemma conj_section (h : Horiz G) (g : Vec d) :
    G.mul (G.inv (s G h)) (G.mul g (s G h)) =
      point G (part G 1 g) (part G 2 g - B G h (part G 1 g))
        (part G 3 g + F G (part G 1 g) h - D G h (part G 2 g) - F G h (part G 1 g)) := by
  have hs : s G h = point G h 0 0 := by simp [point,V]
  have he : G.mul g (s G h) =
      G.mul (s G h) (point G (part G 1 g) (part G 2 g - B G h (part G 1 g))
        (part G 3 g + F G (part G 1 g) h - D G h (part G 2 g) - F G h (part G 1 g))) := by
    rw [hs]
    conv_lhs => rw [← point_parts G g]
    rw [mul_point,mul_point,B]
    congr 1
    · exact add_comm _ _
    · abel
    simp only [← Dlinear_apply,map_zero]
    abel
  rw [he,G.inv_mul_cancel]

lemma middle_conj (h : Horiz G) (g : Vec d) :
    middle G (G.mul (G.inv (s G h)) (G.mul g (s G h))) =
      middle G g - B G h (part G 1 g) := by
  rw [conj_section,middle,part_one,part_two,middle];abel

#print axioms center_mul
#print axioms conj_section
end Cyclic.Sharp.Vertical.SparseChart
