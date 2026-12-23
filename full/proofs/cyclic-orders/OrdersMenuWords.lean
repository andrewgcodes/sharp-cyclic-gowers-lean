import OrdersMenuTensor

/-! Word sums may visit the same endpoint repeatedly. Only
nonzero coefficients require membership in the chart. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I H J V : Type} [Fintype J] [AddCommGroup V] {n d b : ℕ}

def eval (v : J → V) (w : J → ℤ) := ∑ j, w j • v j

def cost (w : J → ℤ) := ∑ j, (w j).natAbs

lemma eval_map {U : Type} [AddCommGroup U] (L : V →+ U) (f : J → V) (w : J → ℤ) :
    eval (fun j => L (f j)) w = L (eval f w) := by simp only [eval,map_sum,map_zsmul]

lemma eval_sub (f g : J → V) (w : J → ℤ) :
    eval (fun j => f j - g j) w = eval f w - eval g w := by
  simp only [eval,smul_sub,sum_sub_distrib]

lemma eval_eq {f g : J → V} (w : J → ℤ) (h : ∀ j, w j ≠ 0 → f j = g j) :
    eval f w = eval g w := by
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  rw [h i hi]

lemma eval_integral {f : J → I → ℝ} {w : J → ℤ}
    (h : ∀ j, w j ≠ 0 → Integral (f j)) : Integral (eval f w) := by
  apply Integral.sum
  intro j _
  by_cases hj : w j = 0
  · rw [hj,zero_smul];exact Integral.zero
  exact (h j hj).zsmul _

lemma eval_bounded {f : J → I → ℝ} {w : J → ℤ}
    (h : ∀ j, w j ≠ 0 → Bounded n (f j)) (hw : cost w ≤ 2^b) :
    Bounded (b+n) (eval f w) := by
  intro i
  rw [eval,Finset.sum_apply,pow_add]
  apply (abs_sum_le_sum_abs _ _).trans
  have h₁ (j : J) : |((w j • f j) i)| ≤ (↑(w j).natAbs:ℝ)*2^n := by
    by_cases hj : w j = 0
    · simp [hj]
    rw [Pi.smul_apply,zsmul_eq_mul,abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (h j hj i) (by positivity)
  apply (sum_le_sum (fun j _ => h₁ j)).trans
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)

theorem word (M : Sheet I H V d) (x : J → I → ℝ) (e : J → H → ℝ) (v : J → V)
    (w : J → ℤ) (hw : cost w ≤ 2^b)
    (h : ∀ j, w j ≠ 0 → Bounded n (x j) ∧ Bounded n (e j) ∧
      Integral (e j - M.Q (x j)) ∧ v j = M.read (x j,e j)) :
    Bounded (b+n) (eval x w) ∧ Bounded (b+n) (eval e w) ∧
    Integral (eval e w - M.Q (eval x w)) ∧ eval v w = M.read (eval x w,eval e w) := by
  refine ⟨eval_bounded (fun j hj => (h j hj).1) hw,
    eval_bounded (fun j hj => (h j hj).2.1) hw,?_,?_⟩
  · rw [← eval_map,← eval_sub]
    exact eval_integral fun j hj => (h j hj).2.2.1
  rw [← show eval (fun j => (x j,e j)) w = (eval x w,eval e w) by
    apply Prod.ext <;> simp [eval,Prod.fst_sum,Prod.snd_sum],← eval_map]
  exact eval_eq _ (fun j hj => (h j hj).2.2.2)

#print axioms word
end Cyclic.Orders.Joint.Menu
end
