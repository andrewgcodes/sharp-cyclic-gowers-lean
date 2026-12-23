import OrdersUnitsNearFourQuad

/-! A simultaneous shear of the quadratic coordinates and one clocked
output. The last row is the difference of clock times the final
integer polynomial. Its cubic terms cancel before the matrix is formed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical
set_option autoImplicit false
variable {r s : ℕ}

structure Plan (r s : ℕ) where
  J : Fin s → Quad r
  P : Quad r
  U : Vec s
  j_int : ∀ a, Whole (J a)
  p_int : Whole P
  u_int : ∀ a, Z (U a)

namespace Plan
variable (A : Plan r s)

def hidden (x : Vec r) : Vec s := fun a => eval (A.J a) x
def final (z : Vec r) (y : Vec s) : ℝ := eval A.P z + ∑ i, A.U i * y i
def total (v : Col r s) := lin A.P (pairs v) + ∑ i, A.U i * v (.y i)
def change (u x : Vec (r+1)) := inc A.P u x + ∑ i, A.U i * inc (A.J i) u x

lemma change_add (u x y : Vec (r+1)) :
    A.change u (x+y) = A.change u x + A.change u y := by
  simp only [change,inc_add,mul_add,sum_add_distrib]
  ring

lemma change_smul (u x : Vec (r+1)) (a : ℝ) :
    A.change u (a • x) = a * A.change u x := by
  simp only [change,inc_scale,mul_left_comm (A.U _) a,← mul_sum,mul_add]

lemma change_comp (u v x : Vec (r+1)) :
    A.change (u+v) x = A.change v x + A.change u (x + x 0 • step v) := by
  simp only [change,inc_comp,mul_add,sum_add_distrib]
  ring

@[simp] lemma change_zero (x : Vec (r+1)) : A.change 0 x = 0 := by simp [change]
@[simp] lemma change_zero_arg (u : Vec (r+1)) : A.change u 0 = 0 := by simp [change]

def act (u : Vec (r+1)) (v : Col r s) : Col r s
  | .base => v .base
  | .x i => v (.x i) + u i * v .base
  | .y i => v (.y i) + inc (A.J i) u (X v)
  | .pair i j => v (.pair i j) + u i*v (.x j) + u j*v (.x i) + u i*u j*v .base
  | .last => v .last + u 0 * (A.total v + A.change u (X v)) + A.change u (T v)

lemma X_act (u : Vec (r+1)) (v : Col r s) :
    X (A.act u v) = X v + X v 0 • step u := by
  funext i
  by_cases h : i = 0 <;> simp [X,step,h,act,mul_comm]

lemma T_act (u : Vec (r+1)) (v : Col r s) :
    T (A.act u v) = (T v + T v 0 • step u) + u 0 • X (A.act u v) := by
  funext i
  by_cases h : i = 0 <;> simp [X,T,step,h,act]; ring

lemma pairs_act (u : Vec (r+1)) (v : Col r s) (i j : Fin (r+1)) :
    pairs (A.act u v) i j = pairs v i j +
      (step u i*X v j + step u j*X v i + step u i*step u j*X v 0) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [pairs,X,step,hi,hj,act]; ring

lemma total_act (u : Vec (r+1)) (v : Col r s) :
    A.total (A.act u v) = A.total v + A.change u (X v) := by
  simp only [total,change,inc,lin,pairs_act,act,mul_add,sum_add_distrib]
  ring

lemma act_add (u v : Vec (r+1)) (z : Col r s) : A.act (u+v) z = A.act u (A.act v z) := by
  funext i
  cases i with
  | base => rfl
  | x i => simp only [act,Pi.add_apply];ring
  | pair i j => simp only [act,Pi.add_apply];ring
  | y i => rw [act,act,act,inc_comp,A.X_act,add_assoc]
  | last =>
    rw [act,act,act,Pi.add_apply,A.T_act,A.change_add,A.change_smul,A.total_act,
      A.change_comp,A.change_comp,A.X_act]
    ring

@[simp] lemma act_zero (v : Col r s) : A.act 0 v = v := by
  funext i
  cases i <;> simp [act]

lemma change_int {u x : Vec (r+1)} (hu : Nil.integral u) (hx : ∀ i, Z (x i)) :
    Z (A.change u x) :=
  (A.p_int.inc_int hu hx).add (Z.sum fun i => (A.u_int i).mul ((A.j_int i).inc_int hu hx))

lemma total_int {v : Col r s} (hv : ∀ i, Z (v i)) : Z (A.total v) := by
  have hx (i) : Z (X v i) := by unfold X;split <;> exact hv _
  have hw (i j) : Z (pairs v i j) := by
    unfold pairs
    split
    · exact hx _
    split
    · exact hx _
    exact hv _
  exact (Z.sum fun i => Z.sum fun j => (A.p_int i j).mul (hw i j)).add
    (Z.sum fun i => (A.u_int i).mul (hv _))

lemma act_integral {u : Vec (r+1)} (hu : Nil.integral u) {v : Col r s} (hv : ∀ i, Z (v i)) :
    ∀ i, Z (A.act u v i) := by
  have hx (i) : Z (X v i) := by unfold X;split <;> exact hv _
  have ht (i) : Z (T v i) := by unfold T;split <;> exact hv _
  have h (i) : Z (u i) := hu i
  intro i
  cases i with
  | base => exact hv _
  | x i => exact (hv _).add ((h i).mul (hv _))
  | y i => exact (hv _).add ((A.j_int i).inc_int hu hx)
  | pair i j => exact (((hv _).add ((h i).mul (hv _))).add
      ((h j).mul (hv _))).add (((h i).mul (h j)).mul (hv _))
  | last =>
    exact ((hv .last).add ((h 0).mul ((A.total_int hv).add (A.change_int hu hx)))).add (A.change_int hu ht)

#print axioms act_add
#print axioms act_integral
end Plan
end Cyclic.Orders.NearFour.Gate.Compiler
end
