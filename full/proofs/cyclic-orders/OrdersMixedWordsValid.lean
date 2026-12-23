import OrdersMixedWordsPrivate

/-! Evaluate a signed horizontal word after differencing
in the suffix. Every scalar entry uses the same denominator. -/
noncomputable section
namespace Cyclic.Orders.Joint.Mixed
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open Walks (Palette)
open Digits (Tuple)
open Tests (Ask TrueAt Value)
open NearFour (Formal)
variable {n₀ s t : ℕ} {I : Type} [Fintype I] [AddCommGroup I]

section
variable {f : I → ZMod p → ZMod p → ℝ} (F : Family n e W f) (R : Private n s W f)

def diff (q : ℕ) (y z : ZMod p) (g : ZMod p → ZMod p → ℝ) (x : ZMod p) :=
  q • (g x y - g x z)

def measured (q : ℕ) (y z : ZMod p) (w : Formal (ZMod p)) : Value I n :=
  Sum.elim (fun a => w.eval (diff q y z (f a))) (fun i => w.eval (diff q y z (F.P i)))

lemma private_case {w : Formal (ZMod p)} {a : I} (ha : R.S a)
    {y z : ZMod p} (hy : R.tag a y = R.tag a z)
    (hw : w.length ≤ 2^l) :
    Wide.Pair (R.V a) W (l+1+(2*n+(s+1))) (l+1+(2*n+(s+1)))
      (w.eval (diff R.q y z (f a))) := by
  have hc : Menu.cost (Stack.net w) ≤ 2^(l+1) :=
    (Stack.net_mass w).trans ((Nat.mul_le_mul_right 2 hw).trans_eq (pow_succ _ _).symm)
  have h : ∀ x, Wide.Pair (R.V a) W (2*n+(s+1)) (2*n+(s+1))
      (diff R.q y z (f a) x) := fun x => R.hit a ha x y z hy
  rw [← Stack.net_eval]
  exact Wide.evaluate h hc

#print axioms private_case
end

/-! The two suffixes share the second label. After
taking their difference the only unrestricted term is an input
label, killed by the signed word. -/
section
variable {f : I → ZMod p → ZMod p → ℝ} (F : Family n e W f) (R : Private n s W f)

open NearFour.Formal (eval_sub_fun eval_add_fun)
open Tests (delta)

omit [Fintype I] in
theorem edge_case (q : ℕ) (hq : q ≤ 2^s) (a b : I)
    {w : Formal (ZMod p)} {y z : ZMod p} (hy : F.right a b y = F.right a b z)
    (hw : w.length ≤ 2^l) (hv : w.Valid (F.left a b)) :
    IBox (l+1+(s+(n+e+1))) W (delta F.key (measured F q y z w) a b) := by
  let X := fun i => q • (F.X a b i y - F.X a b i z)
  let H := diff q y z (f a) + diff q y z (f b) - diff q y z (f (a+b)) -
    diff q y z (F.P (F.key a b)) - X ∘ F.left a b
  have hh (x) : IBox (s+(n+e+1)) W (H x) := by
    have hx := Digits.rescale ((F.defect a b x y).sub (F.defect a b x z)) hq le_rfl
    rw [hy,sub_sub_sub_cancel_right] at hx
    simp only [H,Pi.sub_apply,Pi.add_apply,Function.comp_apply,diff,X]
    convert hx using 1
    simp only [smul_add,smul_sub]
    abel
  have hc : Menu.cost (Stack.net w) ≤ 2^(l+1) :=
    (Stack.net_mass w).trans ((Nat.mul_le_mul_right 2 hw).trans_eq (pow_succ _ _).symm)
  have h := Wide.grouped hh hc
  have ht : w.eval (X ∘ F.left a b) = 0 :=
    hv.eval_eq_zero _ (fun x y he => congrArg X he)
  unfold H at h
  rw [Stack.net_eval,eval_sub_fun,ht,sub_zero,eval_sub_fun,eval_sub_fun,eval_add_fun] at h
  exact h

#print axioms edge_case
end

/-! A single pair of partitions suffices for each
entry. All suffix tests are independent of the word length. -/
section
variable {f : I → ZMod p → ZMod p → ℝ} (F : Family n e W f) (R : Private n s W f)

def horizontal : Ask I → ZMod p → Idx n
  | .inl _ => fun _ => ⟨0,by positivity⟩
  | .inr (a,b) => F.left a b

def vertical : Ask I → ZMod p → Idx (s+n)
  | .inl a => Batch.widen (Nat.le_add_right s n) ∘ R.tag a
  | .inr (a,b) => Batch.widen (Nat.le_add_left n s) ∘ F.right a b

def price (n s l : ℕ) := l+1+(2*n+(s+1))

theorem valid (he : e ≤ n) {y z : ZMod p} {w : Formal (ZMod p)} (hw : w.length ≤ 2^l)
    {a : Ask I} (ha : Tests.legal R.S a) (hu : w.Valid (horizontal F a))
    (hv : vertical F R a y = vertical F R a z) :
    TrueAt F.key R.V W (price n s l) (measured F R.q y z w) a := by
  rcases a with i|⟨i,j⟩
  · have hi : R.tag i y = R.tag i z := Batch.widen_inj (Nat.le_add_right s n) hv
    exact private_case R ha hi hw
  have hi : F.right i j y = F.right i j z := Batch.widen_inj (Nat.le_add_left n s) hv
  exact (edge_case F _ R.bound i j hi hw hu).mono (show l+1+(s+(n+e+1)) ≤ price n s l by
    unfold price;omega)

#print axioms valid
end

end Cyclic.Orders.Joint.Mixed
end
