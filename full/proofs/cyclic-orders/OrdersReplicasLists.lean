import OrdersReplicasPrivate

/-! Use the three private lists for each replica and
a single shared list for the initial allowance and first test.
Adding the shared block does not triple the rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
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

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


open NearFour.Three (box_add box_sub)
open NearFour.Formal (Valid eval_sub eval_sub_fun eval_add_fun)
variable {a b h : I} {i j : Formal H}

variable {d₁ d₂ : ℕ}

lemma plus {P : Fin d₁ → ℝ} {Q : Fin d₂ → ℝ} {x y : ℝ}
    (hx : Wide.Pair P W m l x) (hy : Wide.Pair Q W m l y) :
    Wide.Pair (Fin.append P Q) W m (l+1) (x+y) := by
  obtain ⟨a,b,h₁,h₂,rfl⟩ := hx
  obtain ⟨c,d,h₃,h₄,rfl⟩ := hy
  exact ⟨_,_,h₁.append h₃,box_add h₂ h₄,by abel⟩

def three (P : I → Fin r → ℝ) (x : Trio I) :=
  Fin.append (Fin.append (P x.1) (P x.2.1)) (P x.2.2)

omit [Fintype I] [AddCommGroup I] [AddCommGroup H] in
theorem pay_three {p : I → H → Idx (Wide.tags n)} {P : I → Fin r → ℝ}
    (h : Alone n f p P W) {x : Trio I} {k : Formal H}
    (hi : i.Valid (p x.1)) (hj : j.Valid (p x.2.1)) (hk : k.Valid (p x.2.2))
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l) :
    Wide.Pair (three P x) W (l+1+1) (l+1+Walks.side*n+2) (pay x i j k f) := by
  have hh := paid h hk lk
  obtain ⟨a,b,h₁,h₂,he⟩ := hh
  exact plus (plus (paid h hi li) (paid h hj lj))
    ⟨a,b,h₁,h₂.mono (Nat.le_succ _),he⟩

lemma cover {P : Fin d₁ → ℝ} {x y : ℝ} (h : Wide.Pair P W m l y)
    (he : IBox k (Fin.append W U) (x-y)) (hm : m ≤ A) (hl : l+1 ≤ A) (hk : k+1 ≤ A) :
    ∃ u v, IBox A P u ∧ IBox A (Fin.append W U) v ∧ x=u+v := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  have hv' : IBox l (Fin.append W U) v := by simpa only [add_zero] using hv.append (IBox.zero U l)
  exact ⟨u,_,hu.mono hm,(box_add (hv'.mono (le_max_left l k))
    (he.mono (le_max_right l k))).mono (by omega),by abel⟩

#print axioms pay_three
#print axioms cover
end Cyclic.Orders.Joint.Replicas
end
