import OrdersMixedWordsValid

/-! Read a bounded family of actual rows with one
integer tuple. Appending the tuples preserves their joint defect
bound at the sum of the bit costs. -/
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

def Sees (T : ZMod p → Fin r → ℤ) (g : ZMod p → ZMod p → ℝ) :=
  ∀ (u v : Formal (ZMod p)), u.eval T = v.eval T → ∀ q y z,
    u.eval (diff q y z g) = v.eval (diff q y z g)

lemma one_sees {T : ZMod p → Fin r → ℤ} {g : ZMod p → ZMod p → ℝ}
    {C : ZMod p → Vec r} (hg : ∀ x y, g x y = eval (C y) (T x)) : Sees T g := by
  intro u v he q y z
  let A : (Fin r → ℤ) →+ ℝ := AddMonoidHom.mk' (fun w => q • (eval (C y) w - eval (C z) w))
    (by intro a b; simp only [eval,Pi.add_apply,add_smul,sum_add_distrib,smul_add,smul_sub];abel)
  have ht : diff q y z g = fun x => A (T x) := by
    funext x
    simp only [diff,hg]
    rfl
  rw [ht,Formal.eval_map,Formal.eval_map,he]

#print axioms one_sees
end

/-! Simultaneous measurement of all fixed positions.
The first-stage prototypes and the actual rows can be appended
without any extra normalization. -/
section
open NearFour.Formal (eval_sub)

lemma split {T : ZMod p → Fin r → ℤ} {V : ZMod p → Fin m → ℤ}
    {u v : Formal (ZMod p)} (h : u.eval (fun x => Fin.append (T x) (V x)) =
        v.eval (fun x => Fin.append (T x) (V x))) :
    u.eval T = v.eval T ∧ u.eval V = v.eval V := by
  have hh := Digits.split (z:=T) (v:=V) (w:=u-v) (by rw [eval_sub,h,sub_self])
  simpa only [eval_sub,sub_eq_zero] using hh

theorem stack (g : Fin j → ZMod p → ZMod p → ℝ) (h : ∀ i, Leaf n e W (g i)) :
    ∃ (r : ℕ) (T : ZMod p → Fin r → ℤ), Tuple (j*n) T ∧ ∀ i, Sees T (g i) := by
  induction j with
  | zero =>
    rw [zero_mul]
    refine ⟨0,fun _ => 0,⟨le_rfl,fun _ i => Fin.elim0 i,?_⟩,fun i => Fin.elim0 i⟩
    unfold NearFour.Regular
    apply (card_le_univ _).trans
    simp
  | succ j ih =>
    obtain ⟨r,T,hT,ht⟩ := ih (fun i => g i.succ) (fun i => h i.succ)
    rw [show (j+1)*n = n+j*n by ring]
    refine ⟨_,_,(h 0).tuple.append hT,?_⟩
    intro i u v he
    obtain ⟨h₁,h₂⟩ := split he
    cases i using Fin.cases with
    | zero => exact one_sees (h 0).formula u v h₁
    | succ i => exact ht i u v h₂

#print axioms split
#print axioms stack
end

/-! Two words with equal measured values agree exactly
on the fixed stack. In particular no contribution from the
second intersection is ever charged to the first. -/
section
variable {f : I → ZMod p → ZMod p → ℝ} (F : Family n e W f) (R : Private n s W f)

theorem measurement {S : I → Prop} {P : I → Vec r}
    (D : Tests.First j k m t W P F.key S) :
    ∃ (d : ℕ) (T : ZMod p → Fin d → ℤ), Tuple (j*n+j*n) T ∧
      ∀ u v : Formal (ZMod p), u.eval (Meet.lift T) = v.eval (Meet.lift T) →
        ∀ q y z l, Tests.Match D l (measured F q y z u - measured F q y z v) := by
  obtain ⟨r,T,hT,h⟩ := stack (fun i => f (D.a i)) (fun i => F.row (D.a i))
  obtain ⟨s,V,hV,h'⟩ := stack (fun i => F.P (D.c i)) (fun i => F.reg (D.c i))
  refine ⟨_,_,hT.append hV,?_⟩
  intro u v he q y z l i
  obtain ⟨h₁,h₂⟩ := split (Meet.equal he)
  change IBox l W (u.eval (diff q y z (f (D.a i))) - v.eval (diff q y z (f (D.a i)))) ∧
    IBox l W (u.eval (diff q y z (F.P (D.c i))) - v.eval (diff q y z (F.P (D.c i))))
  rw [h i u v h₁ q y z,h' i u v h₂ q y z,sub_self,sub_self]
  exact ⟨IBox.zero _ _,IBox.zero _ _⟩

#print axioms measurement
end

end Cyclic.Orders.Joint.Mixed
end
