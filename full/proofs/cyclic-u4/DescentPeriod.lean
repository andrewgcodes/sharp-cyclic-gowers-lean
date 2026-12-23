import DescentLifting
import DescentSection

/-! The second differential on the cover vanishes modulo one on two
period increments. Thus the first differential along the period kernel
is a character of that kernel, unchanged by changing the section. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip Cube
set_option autoImplicit false

variable {U : Type} [AddCommGroup U] {q : U → ℚ}

def LinearMod.diffHom (hq : LinearMod q) (x : U) : U →+ AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun y => circle (Cube.deriv q y x)) (by
    intro b c
    rw [← map_add,← sub_eq_zero,← map_sub,← whole_iff]
    convert hq x b c using 1
    unfold Cube.deriv plane
    rw [← add_assoc]
    abel)

lemma QuadraticMod.times (hq : QuadraticMod q) (x b c : U) (n : ℕ) :
    circle (plane q x b (n • c)) = n • circle (plane q x b c) := by
  have e (u : U) : circle (plane q x b u) = (hq.linear b).diffHom x u := by
    change _ = circle (q (x + u + b) - q (x + u) - (q (x + b) - q x))
    rw [show x + u + b = x + b + u by abel]
    unfold plane
    congr 1
    abel
  rw [e,e,map_nsmul]

lemma plane_comm (q : U → ℚ) (x b c : U) :
    plane q x b c = plane q x c b := by
  unfold plane
  rw [show x+b+c=x+c+b by abel]
  abel

variable {p j : ℕ} {r : J p j → ℚ}

theorem QuadraticMod.period_pair (hr : QuadraticMod r) (x b c : J p j) :
    Whole (plane r x (p • b) (p • c)) := by
  rw [whole_iff,hr.times,plane_comm,hr.times,← mul_smul,← hr.times,← pow_two,annihilate]
  simp [plane]

def vertical (r : J p j → ℚ) (b x : J p j) := Cube.deriv r (p • b) x

lemma QuadraticMod.vertical_period (hr : QuadraticMod r) (x b c : J p j) :
    Whole (vertical r b (x + p • c) - vertical r b x) := by
  convert hr.period_pair x c b using 1
  unfold vertical Cube.deriv plane
  abel

def QuadraticMod.kernelHom (hr : QuadraticMod r) (x : J p j) :
    J p j →+ AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun b => circle (vertical r b x)) (by
    intro b c
    rw [← map_add,← sub_eq_zero,← map_sub,← whole_iff]
    convert hr.period_pair x b c using 1
    unfold vertical Cube.deriv plane
    rw [smul_add,← add_assoc]
    abel)

def unitJ (p : ℕ) (i : Fin j) : J p j := Pi.single i 1

lemma periodVector_sum (k : Fin j → ℤ) :
    periodVector p k = ∑ i, k i • unitJ p i := by
  simpa only [unitJ,periodVector,← Pi.single_smul,zsmul_eq_mul,mul_one]
    using (univ_sum_single (periodVector p k)).symm

theorem QuadraticMod.period_sum (hr : QuadraticMod r) (x : J p j) (k : Fin j → ℤ) :
    Whole (r (x + p • periodVector p k) - r x -
      ∑ i, (k i : ℚ) * vertical r (unitJ p i) x) := by
  rw [whole_iff,map_sub,sub_eq_zero]
  change hr.kernelHom x (periodVector p k) = _
  rw [periodVector_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,← zsmul_eq_mul,map_zsmul]
  rfl

#print axioms QuadraticMod.period_pair
#print axioms QuadraticMod.period_sum

end Cyclic.Descent
