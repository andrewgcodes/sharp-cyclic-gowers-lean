import OrdersUnitsNearFourGraded

/-! On consistent point columns the lifted action is the difference
of integer polynomials. The same action works for every integer point
in the fibre, without any selection of cut intervals. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ}

lemma X_col (x : Vec (r+1)) (y : Vec s) (v) (h) :
    X (col x y v h) = aug (tail x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [col]
  | succ i => simp [X,col,tail]

lemma T_col (x : Vec (r+1)) (y : Vec s) (h) :
    T (col x y (square x) h) = x 0 • aug (tail x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [col]
  | succ i => simp [T,col,tail,square]

lemma pairs_col (x : Vec (r+1)) (y : Vec s) (h) :
    pairs (col x y (square x) h) = square (aug (tail x)) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pairs,col,X_col,square,tail]

namespace Plan
variable (A : Plan r s)

lemma hidden_integral (x : Vec r) (hx : Nil.integral x) : Nil.integral (A.hidden x) :=
  fun i => (A.j_int i).eval_int hx

lemma final_integral (x : Vec r) (y : Vec s) (hx : Nil.integral x) (hy : Nil.integral y) :
    Z (A.final x y) :=
  (A.p_int.eval_int hx).add (Z.sum fun i => (A.u_int i).mul (hy i))

lemma total_col (x : Vec (r+1)) (y : Vec s) (h) :
    A.total (col x y (square x) h) = A.final (tail x) y := by
  rw [total,pairs_col]
  rfl

lemma change_col (u x : Vec (r+1)) (y : Vec s) :
    A.final (tail x) y + A.change u (aug (tail x)) =
      A.final (tail (u+x)) (y + A.hidden (tail (u+x)) - A.hidden (tail x)) := by
  simp only [final,change,inc_aug,Pi.sub_apply,Pi.add_apply,hidden,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib]
  ring

lemma act_last (u x : Vec (r+1)) (y : Vec s) (h : ℝ) :
    A.act u (col x y (square x) h) .last =
      h + (u 0+x 0) * A.final (tail (u+x)) (y+A.hidden (tail (u+x))-A.hidden (tail x))
        - x 0*A.final (tail x) y := by
  rw [act,A.total_col,X_col,T_col,A.change_smul,← A.change_col]
  change h + _ + _ = _
  ring

def build (E : Vec r → Vec s → ℝ)
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R → |E z y| ≤ cost r s R)
    (hl : ∀ R : ℝ, 1 ≤ R → ∀ z y z' y', ‖z‖ ≤ R → ‖y‖ ≤ R → ‖z'‖ ≤ R → ‖y'‖ ≤ R →
      |E z y - E z' y'| ≤ cost r s R * max ‖z-z'‖ ‖y-y'‖) : Gate r s where
  toShearHom := A.hom
  J := A.hidden
  α z y := A.final z y + E z y
  E := E
  J_integral := A.hidden_integral
  E_bound := hb
  E_lip := hl
  apply_base u x y v h := by
    change (A.mat u *ᵥ _) _ = _
    rw [A.mat_act]
    rfl
  apply_x u x y v h i := by
    change (A.mat u *ᵥ _) _ = _
    rw [A.mat_act,act]
    change x i + u i * 1 = _
    rw [mul_one,add_comm]
  apply_y u x y v h j := by
    change (A.mat u *ᵥ _) _ = _
    rw [A.mat_act,act,X_col,inc_aug]
    exact (add_sub_assoc (y j) _ _).symm
  apply_pair u x y v h i j := by
    change (A.mat u *ᵥ _) _ = _
    rw [A.mat_act,act]
    change v i j + u i*x j + u j*x i + u i*u j*1 = _
    rw [mul_one]
  apply_last u x y h hx hy hh := by
    have ht : Nil.integral (tail x) := fun i => hx i.succ
    have hz : Z (h - x 0 * A.final (tail x) y) :=
      Z.sub hh (Z.mul (hx 0) (A.final_integral _ _ ht hy))
    obtain ⟨a,ha⟩ := hz
    refine ⟨a,?_⟩
    dsimp only
    change (A.mat u *ᵥ col x y (square x) h) _ - _ = _
    rw [A.mat_act,A.act_last,add_sub_cancel_right,← ha]
    ring

#print axioms act_last
#print axioms build
end Plan
end Cyclic.Orders.NearFour.Gate.Compiler
end
