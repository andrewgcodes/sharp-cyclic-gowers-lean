import OrdersUnitsNearFourAction
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A matrix on the ambient free vector of slots. Multiplicativity
holds on all columns, including the independent ordered pair slots. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ}

lemma X_add (v w : Col r s) : X (v+w) = X v + X w := by
  funext i
  by_cases hi : i=0 <;> simp [X,hi]
lemma T_add (v w : Col r s) : T (v+w) = T v + T w := by
  funext i
  by_cases hi : i=0 <;> simp [T,hi]
lemma X_scale (v : Col r s) (b : ℝ) : X (b • v) = b • X v := by
  funext i
  by_cases hi : i=0 <;> simp [X,hi]
lemma T_scale (v : Col r s) (b : ℝ) : T (b • v) = b • T v := by
  funext i
  by_cases hi : i=0 <;> simp [T,hi]

namespace Plan
variable (A : Plan r s)

lemma total_add (v w : Col r s) : A.total (v+w) = A.total v + A.total w := by
  have he (i j) : pairs (v+w) i j = pairs v i j + pairs w i j := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [pairs,X_add,hi,hj]
  simp only [total,lin,he,Pi.add_apply,mul_add,sum_add_distrib]
  ring

lemma total_scale (v : Col r s) (b : ℝ) : A.total (b • v) = b * A.total v := by
  have he (i j) : pairs (b • v) i j = b * pairs v i j := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [pairs,X_scale,hi,hj]
  simp only [total,lin,he,Pi.smul_apply,smul_eq_mul,mul_left_comm _ b,mul_add,mul_sum]

def linear (u : Vec (r+1)) : Col r s →ₗ[ℝ] Col r s where
  toFun := A.act u
  map_add' v w := by
    funext i
    cases i <;> simp only [act,Pi.add_apply,X_add,T_add,A.total_add,A.change_add,inc_add] <;> ring
  map_smul' b v := by
    funext i
    cases i <;> simp only [act,Pi.smul_apply,smul_eq_mul,X_scale,T_scale,A.total_scale,
      A.change_smul,inc_scale,RingHom.id_apply] <;> ring

def mat (u : Vec (r+1)) : ShearMatrix (r+1) s := LinearMap.toMatrix' (A.linear u)

theorem mat_act (u : Vec (r+1)) (v : Col r s) : A.mat u *ᵥ v = A.act u v :=
  LinearMap.toMatrix'_mulVec _ _

theorem mat_entry (u : Vec (r+1)) (i j) : A.mat u i j = A.act u (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

theorem mat_add (u v : Vec (r+1)) : A.mat (u+v) = A.mat u * A.mat v := by
  rw [mat,mat,mat,← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearMap.ext (A.act_add u v))

theorem mat_zero : A.mat 0 = 1 := by
  rw [mat,show A.linear 0 = LinearMap.id from LinearMap.ext A.act_zero,LinearMap.toMatrix'_id]

theorem mat_integral (u : Vec (r+1)) (hu : Nil.integral u) (i j) :
    ∃ a : ℤ, A.mat u i j = (a:ℝ) := by
  rw [mat_entry]
  apply A.act_integral hu
  intro b
  rw [Pi.single_apply]
  split
  · exact Z.one
  exact Z.zero

lemma mat_x_base (u : Vec (r+1)) (i) : A.mat u (.x i) .base = u i := by
  simp [mat_entry,act]
lemma mat_pair_base (u : Vec (r+1)) (i j) : A.mat u (.pair i j) .base = u i*u j := by
  simp [mat_entry,act]
lemma mat_pair_x (u : Vec (r+1)) (i j k) :
    A.mat u (.pair i j) (.x k) = (if i=k then u j else 0) + (if j=k then u i else 0) := by
  simp [mat_entry,act,Pi.single_apply,mul_ite,add_comm]

#print axioms mat_act
#print axioms mat_add
#print axioms mat_integral
end Plan
end Cyclic.Orders.NearFour.Gate.Compiler
end
