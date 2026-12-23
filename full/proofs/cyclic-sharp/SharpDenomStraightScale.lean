import SharpDenomStraightDefs
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Splitting a rational cross polynomial into its homogeneous bilinear
and cubic parts by scaling both arguments. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


open LinearMap (BilinForm)

theorem H_cross : Cross (fun _ => 1) 3 (H G χ) := by
  let f := fun i a b => (χ i:ℝ) * F G a b i
  have h (i) : Cross (fun _ => 1) 3 (f i) := by
    have hh := Cross.scale (-(χ i:ℚ)) (w₃_cross G i)
    simpa only [Rat.cast_neg,Rat.cast_intCast,w₃,Pi.neg_apply,neg_mul_neg,f] using hh
  have hs (S : Finset (Fin (count G 3))) :
      Cross (fun _ => 1) 3 (fun x y => ∑ i ∈ S, f i x y) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact hs Finset.univ

theorem homogeneous {k : ℕ} {f : Vec d → Vec d → ℝ} (hf : Cross (fun _ => 1) k f)
    (hk : k ≤ 3) :
    ∃ L : BilinForm ℝ (Vec d),
      (∀ x y t, f (t • x) (t • y) = (t:ℝ)^2 * L x y + t^3 * (f x y - L x y)) ∧
      (k ≤ 2 → ∀ x y, f x y = L x y) ∧ (k < 2 → ∀ x y, f x y = 0) := by
  induction hf with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | pair i j =>
    let L : BilinForm ℝ (Vec d) := LinearMap.mk₂ ℝ (fun x y => x i * y j)
      (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
    refine ⟨L,?_,fun _ _ _ => rfl,by omega⟩
    intro x y t
    change (t • x) i * (t • y) j = t^2*(x i*y j)+t^3*(x i*y j-x i*y j)
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  | left i _ ih | right i _ ih =>
    obtain ⟨L,hL,he,hz⟩ := ih (by omega)
    have h := he (by omega)
    refine ⟨0,?_,?_,?_⟩
    · intro x y t
      simp only [hL,← h,LinearMap.zero_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · intro h' x y
      simp [hz (by omega)]
    · intro h' x y
      simp [hz (by omega)]
  | scale r _ ih =>
    obtain ⟨L,hL,he,hz⟩ := ih hk
    refine ⟨(r:ℝ) • L,?_,?_,?_⟩
    · intro x y t
      simp only [hL,LinearMap.smul_apply,smul_eq_mul]
      ring
    · intro h x y
      simp [he h]
    · intro h x y
      simp [hz h]
  | add _ _ ih ig =>
    obtain ⟨L,hL,he,hz⟩ := ih hk
    obtain ⟨M,hM,he',hz'⟩ := ig hk
    refine ⟨L+M,?_,?_,?_⟩
    · intro x y t
      simp only [hL,hM,LinearMap.add_apply]
      ring
    · intro h x y
      simp [he h,he' h]
    · intro h x y
      simp [hz h,hz' h]
  | mono h _ ih =>
    obtain ⟨L,hL,he,hz⟩ := ih (h.trans hk)
    exact ⟨L,hL,fun h' => he (h.trans h'),fun h' => hz (lt_of_le_of_lt h h')⟩

def H₂form : BilinForm ℝ (Horiz G) := (homogeneous (H_cross G χ) le_rfl).choose

theorem H₂form_apply (x y : Horiz G) : H₂form G χ x y = H₂ G χ x y := by
  have h := (homogeneous (H_cross G χ) le_rfl).choose_spec.1 x y (-1)
  change H G χ ((-1:ℝ) • x) ((-1:ℝ) • y) = (-1:ℝ)^2 * H₂form G χ x y +
    (-1:ℝ)^3 * (H G χ x y-H₂form G χ x y) at h
  simp only [neg_one_smul] at h
  unfold H₂
  linarith only [h]

theorem H_scaled (x y : Horiz G) (t : ℝ) :
    H G χ (t • x) (t • y) = t^2 * H₂ G χ x y + t^3 * H₃ G χ x y := by
  have h : H G χ (t • x) (t • y) = t^2 * H₂form G χ x y +
      t^3 * (H G χ x y-H₂form G χ x y) :=
    (homogeneous (H_cross G χ) le_rfl).choose_spec.1 x y t
  rw [h,H₂form_apply,H₂,H₃]
  ring

theorem q_diagonal (x : Horiz G) :
    q G χ x = H₂ G χ x x / 2 + H₃ G χ x x / 6 := by
  unfold q H₂ H₃
  ring

theorem q_scaled (x : Horiz G) (t : ℝ) :
    q G χ (t • x) = t^2 * H₂ G χ x x / 2 + t^3 * H₃ G χ x x / 6 := by
  rw [q,← neg_smul,H_scaled,H_scaled]
  ring

#print axioms H_cross
#print axioms H_scaled
#print axioms q_scaled
end Cyclic.Sharp.Vertical
end
