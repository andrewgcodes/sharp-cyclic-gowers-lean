import OrdersStackSigned

/-! If the two frozen row tests are short, the live
value belongs to the negative of the private row list, up to the
same input box. No change of the input row is made. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



variable [AddCommGroup H] {f : I → H → ℝ} (F : Family n W e f)

omit [AddCommGroup H] in
lemma reverse_word (w : Formal H) (f : H → ℝ) :
    eval f (-net w) = -w.eval f := by
  rw [← net_eval]
  simp only [eval,Pi.neg_apply,neg_smul,sum_neg_distrib]

omit [Fintype I] in
theorem read (a b : I) (w : Formal H) (hw : w.length ≤ 2^m)
    (hv : w.Valid (F.label a b)) (g : Idx (Wide.tags n) → ℝ)
    (j : H → Idx (Wide.tags n)) (hg : w.Valid j)
    (h₁ : IBox m W (w.eval (f (a+b)))) (h₂ : IBox m W (w.eval (F.P (F.id a b))))
    (hk : m+1+(n+e)+1 ≤ k) :
    ∃ u : H → ℤ, ∃ y : ℝ, cost u ≤ 2^k ∧ IBox k W y ∧
      eval (fun x => f b x - g (j x)) u + y = w.eval (f a) := by
  have h := charge F a b w hw hv
  have H₀ := NearFour.Three.box_add h
    ((NearFour.Three.box_add h₁ h₂).mono (Nat.le_add_right _ (n+e)))
  refine ⟨-net w,_,?_,H₀.mono hk,?_⟩
  · rw [sign_cost]
    exact (net_mass w).trans ((Nat.mul_le_mul_right _ hw).trans
      ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have ht : w.eval (g ∘ j) = 0 := hg.eval_eq_zero _ (fun x y he => congrArg g he)
  have ho : eval (fun x => f b x - g (j x)) (-net w) = -w.eval (f b) := by
    rw [show (fun x => f b x - g (j x)) = f b - (g ∘ j) from rfl,
      reverse_word,Formal.eval_sub_fun,ht,sub_zero]
  rw [ho]
  abel

#print axioms read
end Cyclic.Orders.Joint.Stack
end
