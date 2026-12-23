import SharpDenomStraightScale

/-! On the kernel the commutator is bilinear and the central shift
splits into its alternating part and one coboundary. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


variable {x y z : Horiz G}

theorem A_neg (x y : Horiz G) : A G χ x y = -A G χ y x := by simp [A]

theorem A_self (x : Horiz G) : A G χ x x = 0 := by simp [A]

theorem A_add (x : Horiz G) (hy : y ∈ kernel G χ) (hz : z ∈ kernel G χ) :
    A G χ (x+y) z = A G χ x z + A G χ y z := by
  have h₁ := H_cocycle G χ x y hz
  have h₂ := H_cocycle G χ z x hy
  have h₃ := H_cocycle G χ x z hy
  rw [add_comm z x] at h₂
  rw [add_comm z y] at h₃
  unfold A
  linarith only [h₁,h₂,h₃]

theorem A_add_right (x : Horiz G) (hy : y ∈ kernel G χ) (hz : z ∈ kernel G χ) :
    A G χ z (x+y) = A G χ z x + A G χ z y := by
  rw [A_neg G χ z (x+y),A_add G χ x hy hz,neg_add,← A_neg,← A_neg]

theorem A_neg_left (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    A G χ (-x) y = -A G χ x y := by
  have h := A_add G χ (-x) hx hy
  simp only [neg_add_cancel,A,zero_H,H_zero] at h
  unfold A
  linarith only [h]

theorem A_neg_neg (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    A G χ (-x) (-y) = A G χ x y := by
  rw [A_neg_left G χ hx ((kernel G χ).neg_mem hy),A_neg G χ x (-y),
    A_neg_left G χ hy hx,neg_neg,← A_neg]

def AForm : LinearMap.BilinForm ℝ (kernel G χ) :=
  (H₂form G χ - (H₂form G χ).flip).restrict (kernel G χ)

theorem AForm_apply (x y : kernel G χ) : AForm G χ x y = A G χ x.val y.val := by
  have h := A_neg_neg G χ x.property y.property
  change H₂form G χ x.val y.val - H₂form G χ y.val x.val = _
  rw [H₂form_apply,H₂form_apply,H₂,H₂]
  unfold A at *
  linarith only [h]

theorem AForm_alt : (AForm G χ).IsAlt := by
  intro x
  rw [AForm_apply,A_self]

theorem doubling (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    H G χ (x+x) (y+y) - 2 * H G χ x y =
      H G χ (x+y) (x+y) - H G χ x x - H G χ y y + A G χ x y := by
  have h₁ := H_cocycle G χ (x+x) y hy
  have h₂ := H_cocycle G χ x x hy
  have h₃ := H_cocycle G χ (x+y) x hy
  rw [add_right_comm x y x] at h₃
  have h₄ := A_add_right G χ y hx hx
  rw [A_self,add_zero,add_comm y x] at h₄
  unfold A at *
  linarith only [h₁,h₂,h₃,h₄]

theorem H_twice (x y : Horiz G) :
    H G χ (x+x) (y+y) = 6*H G χ x y - 2*H G χ (-x) (-y) := by
  have h := H_scaled G χ x y 2
  rw [two_smul ℝ x,two_smul ℝ y,H₂,H₃] at h
  linarith only [h]

theorem H_decompose (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    H G χ x y = A G χ x y / 2 + q G χ (x+y) - q G χ x - q G χ y := by
  have h₁ := doubling G χ hx hy
  have h₂ := doubling G χ ((kernel G χ).neg_mem hx) ((kernel G χ).neg_mem hy)
  rw [H_twice] at h₁
  rw [H_twice,neg_neg,neg_neg,A_neg_neg G χ hx hy,← neg_add x y] at h₂
  unfold q
  linarith only [h₁,h₂]

#print axioms AForm_apply
#print axioms AForm_alt
#print axioms H_decompose
end Cyclic.Sharp.Vertical
end
