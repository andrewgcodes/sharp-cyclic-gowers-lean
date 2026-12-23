import OrdersDilationCover
import OrdersOrderedMass

/-! One clock seed for a whole menu fixed before the draw. The
number of random letters is linear in the fibre loss in base K.
There is no factor for the number of target residues. -/
noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {p n m a b : ℕ} [Fact (Nat.Prime p)]

def budget (a b : ℕ) := 2*b+a+1

theorem coded (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : 2^(n*(budget a b*m)) < p)
    (S : ZMod p → Prop) (hs : eps (n*(b*m)) ≤ pr S) :
    pr (fun s : Seed p (2^(n*(budget a b*m))) (2*(budget a b*m)) =>
      ¬ Covers S (2^n) s) ≤ eps (n*(a*m)) := by
  let q := budget a b*m
  have hq : 1 ≤ q := Nat.mul_pos (Nat.succ_pos _) hm
  have hb : 2^n ≤ p := (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right n hq)).trans hp.le
  have he : 1 / ((↑(2^n : ℕ):ℝ)^(2*q)) ≤ eps (n*q)^2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,eps,div_pow,one_pow,← pow_mul,← pow_mul]
    rw [show n*(2*q) = n*q*2 by ring]
  have h := failure S hb hp (eps_pos _).le he ((eps_pos _).trans_le hs)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_right _ (pow_pos (eps_pos (n*(b*m))) 2)
  refine le_trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (eps_pos _).le hs 2) (Cube.pr_range _).1).trans h) ?_
  change eps (n*q) + eps (n*q) ≤ _
  rw [← eps_pow,← Ordered.eps_add']
  have hinc : n*(a*m) + n*(b*m)*2 + 1 ≤ n*q := by
    have h₁ : 1 ≤ n*m := Nat.mul_pos hn hm
    unfold q budget
    nlinarith only [h₁]
  have h₂ := eps_le hinc
  rw [eps,eps,pow_succ,←div_div] at h₂
  unfold eps
  linarith only [h₂]

theorem menu {J : Type} [Fintype J] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : 2^(n*(budget a b*m)) < p) (S : J → ZMod p → Prop)
    (hs : ∀ i, eps (n*(b*m)) ≤ pr (S i)) :
    pr (fun s : Seed p (2^(n*(budget a b*m))) (2*(budget a b*m)) =>
      ∃ i, ¬ Covers (S i) (2^n) s) ≤ Counting.size J * eps (n*(a*m)) :=
  Cube.pr_union_bound (fun i => coded hn hm hp _ (hs i))

#print axioms coded
#print axioms menu
end Cyclic.Orders.Joint.Dilation
end
