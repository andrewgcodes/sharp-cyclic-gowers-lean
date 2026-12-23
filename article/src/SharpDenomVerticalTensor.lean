import SharpDenomVerticalMatrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Integer structure tensors for the associated graded law. Their
rational versions retain the same entries and realize the real brackets. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


open Finset

def tensor {a b c : ℕ} {R : Type} [CommRing R] (T : Fin a → Fin b → Z c) :
    (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R) :=
  LinearMap.mk₂ R (fun x y k => ∑ i, ∑ j, x i * y j * (T i j k:R))
    (by intro x x' y; funext k; simp [add_mul,sum_add_distrib])
    (by intro t x y; funext k; simp [mul_assoc,mul_sum])
    (by intro x y y'; funext k; simp [mul_add,add_mul,sum_add_distrib])
    (by
      intro t x y
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem tensor_real {a b c : ℕ} (T : Fin a → Fin b → Z c)
    (L : Vec a →ₗ[ℝ] Vec b →ₗ[ℝ] Vec c)
    (h : ∀ i j k, (T i j k:ℝ) = L (axis i 1) (axis j 1) k) (x : Vec a) (y : Vec b) :
    tensor T x y = L x y := by
  have he : L x y = ∑ i, ∑ j, x i • y j • L (axis i 1) (axis j 1) := by
    have hx := congrArg (fun f : Vec b →ₗ[ℝ] Vec c => f y)
      (map_sum L (fun i => x i • axis i 1) univ)
    rw [unit_expansion] at hx
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply] at hx
    rw [hx]
    apply sum_congr rfl
    intro i _
    rw [← smul_sum]
    simp only [← map_smul,← map_sum,unit_expansion]
  rw [he]
  funext k
  simp only [tensor,LinearMap.mk₂_apply,Finset.sum_apply,h,Pi.smul_apply,smul_eq_mul,mul_assoc]

def Ccoeff (i j : Fin (count G 1)) : Z (count G 2) :=
  fun k => (C_integral G (integral_unit i) (integral_unit j) k).choose

def Dcoeff (i : Fin (count G 1)) (j : Fin (count G 2)) : Z (count G 3) :=
  fun k => (D_entry G i j k).choose

theorem C_tensor (a b : Horiz G) : tensor (Ccoeff G) a b = C G a b := by
  rw [← Clinear_apply]
  apply tensor_real
  intro i j k
  rw [Clinear_apply]
  exact (C_integral G (integral_unit i) (integral_unit j) k).choose_spec.symm

theorem D_tensor (a : Horiz G) (x : Middle G) : tensor (Dcoeff G) a x = D G a x := by
  rw [← Dlinear_apply]
  apply tensor_real
  intro i j k
  rw [Dlinear_apply]
  exact (D_entry G i j k).choose_spec.symm

def realQ {m : ℕ} (u : VecQ m) : Vec m := fun i => (u i:ℝ)

theorem tensor_rat {a b c : ℕ} (T : Fin a → Fin b → Z c) (x : VecQ a) (y : VecQ b) :
    realQ (tensor T x y) = tensor T (realQ x) (realQ y) := by
  funext k
  simp only [realQ,tensor,LinearMap.mk₂_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

def Brat : VecQ (count G 1) →ₗ[ℚ] VecQ (count G 1) →ₗ[ℚ] VecQ (count G 2) :=
  tensor (Ccoeff G) - (tensor (Ccoeff G) (R := ℚ)).flip

theorem Brat_real (x y : VecQ (count G 1)) :
    realQ (Brat G x y) = B G (realQ x) (realQ y) := by
  have he (u v : VecQ (count G 2)) : realQ (u-v) = realQ u - realQ v := by
    ext i
    simp [realQ]
  simp only [Brat,LinearMap.sub_apply,LinearMap.flip_apply,he,tensor_rat,C_tensor,B]

#print axioms C_tensor
#print axioms D_tensor
#print axioms Brat_real
end Cyclic.Sharp.Vertical
end
