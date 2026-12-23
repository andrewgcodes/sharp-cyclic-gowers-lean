import OrdersPairVectorBox

/-! Evaluate one vector on a family of bounded words.
The entire collection of evaluations uses the same ordered
labels, including when the family is larger than the scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Terminal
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

section
variable {I : Type}

def probes (z : I → Fin r → ℤ) (v : Vec r) (i : I) := eval v (z i)

lemma tags {H : Type} {g : Row k H (Vec r)} (hg : D k n g) (z : I → Fin r → ℤ) :
    D k n (fun x => probes z (g x)) := by
  refine hg.combine (D.zero (l:=0) (V:=Vec r)) le_rfl (fun a _ => probes z a) ?_
  intro a b c d
  exact funext fun i => Menu.eval_sub _ _ _

lemma payment {H : Type} {g f : Row k H (Vec r)}
    (he : ∀ x i, IBox b U ((f x - g x) i))
    {z : I → Fin r → ℤ} (hr : r ≤ n) (hz : ∀ x i, (z x i).natAbs ≤ 2^n) :
    ∀ x i, IBox (2*n+b) U (probes z (f x) i - probes z (g x) i) := by
  intro x i
  unfold probes
  rw [← Menu.eval_sub]
  exact Stencil.combine (he x) hr (hz i)

#print axioms tags
#print axioms payment
end

/-! The terminal case of the three-variable return.
The coefficient chain is joint before the family is evaluated.
This prevents charging a rank for each input of the first slot. -/
section
def Result (p k r n d M H : ℕ) (f : Row k (ZMod p) (Vec r)) :=
  ∀ (I : Type) (z : I → Fin r → ℤ), (∀ x i, (z x i).natAbs ≤ 2^n) →
    ∃ (g : Row k (ZMod p) (I → ℝ)) (m : ℕ) (U : Vec m),
      D k (M*n) g ∧ m ≤ H*(1+d+r*n^2) ∧
      ∀ x i, IBox ((2+M)*n) U (probes z (f x) i - g x i)

theorem finish (A : ℕ) (ha : 1 ≤ A) :
    ∃ M H N : ℕ, 1 ≤ M ∧ 1 ≤ H ∧ ∀ {n p d r e : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → r ≤ n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
      ∀ {W : Vec d} {f : Row 2 (ZMod p) (Vec r)},
      Coefficients.chain (boxes r e W) 2 n f → Result p 2 r n d M H f := by
  obtain ⟨M,H,N,hM,hH,h⟩ := PairVector.box A ha
  refine ⟨M,H,N,hM,hH,?_⟩
  intro n p d r e _ hN hn hr hd he hp W f hf I z hz
  rcases Nat.eq_zero_or_pos r with h₀|h₀
  · subst r
    refine ⟨0,0,0,D.zero,Nat.zero_le _,?_⟩
    intro x i
    simpa only [probes,eval,Finset.sum_empty,Finset.univ_eq_empty,Pi.zero_apply,sub_zero] using
      IBox.zero (0 : Vec 0) ((2+M)*n)
  obtain ⟨g,m,U,hg,hm,hU⟩ := h hN hn h₀ (hr.trans (Nat.le_mul_of_pos_left _ ha)) hd he hp hf
  refine ⟨_,m,U,tags hg z,hm,?_⟩
  rw [add_mul]
  exact payment hU hr hz

#print axioms finish
end

end Cyclic.Orders.Joint.Terminal
end
