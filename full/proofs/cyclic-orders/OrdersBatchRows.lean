import OrdersBatchField

/-! For any valid word the private descriptions bound
all coordinates of the scaled value. No extra index is used
for a coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}


variable (F : Family n W e f) (R : Rows s W f)

omit [AddCommGroup H] in
theorem private_word {a : I} (ha : R.S a) {w : Formal H}
    (hw : w.Valid (R.tag a)) (hl : w.length ≤ 2^l) (i : Fin v) :
    Wide.Pair (R.P a) W (l+1+s) (l+1+s) (R.q • w.eval (project f i a)) := by
  have hlen : cost (Stack.net w) ≤ 2^(l+1) := (Stack.net_mass w).trans
    ((Nat.mul_le_mul_right 2 hl).trans_eq (pow_succ _ _).symm)
  have h := Wide.evaluate (f:=fun x => (R.q • f a x - R.g a (R.tag a x)) i)
    (fun x => R.hit a ha x i) hlen
  let g : H → ℝ := fun x => R.g a (R.tag a x) i
  have hg : w.eval g = 0 := hw.eval_eq_zero _ (fun x y h => by simp only [g,h])
  have he : (fun x => (R.q • f a x - R.g a (R.tag a x)) i) =
      (fun x => (R.q • f a x) i) - g := rfl
  rw [Stack.net_eval,he,Formal.eval_sub_fun,hg,sub_zero,← Formal.eval_apply,eval_scale] at h
  exact h

#print axioms private_word
end Cyclic.Orders.Joint.Batch
end
