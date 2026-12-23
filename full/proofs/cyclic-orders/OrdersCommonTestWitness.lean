import OrdersCommonTestArray

/-! The single measurement has one tag and one set
of columns. Every component inherits those same choices when
the scalar comparison is applied. -/
noncomputable section
namespace Cyclic.Orders.Joint.CommonTest
open Finset
open NearFour (Vec Formal)
open Cube (pr)
open Ordered (Idx)
open Sharp (eps)
open Denom.Exact (IBox)
open Menu (eval)
open Digits (Measured)
open Cyclic.Orders.Joint.Batch (Family Rows Bundle unpack family project)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n v l d k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



variable {g : I → ZMod p → Vec v} {F : Family n W e g}
   {R : Rows s W g} (D : Bundle F R m K)

structure Witness (J : ℕ) where
  q : ℕ
  r : ℕ
  z : ZMod p → Fin r → ℤ
  tag : ZMod p → Idx J
  lo : 1 ≤ q
  hi : q ≤ 2^J
  tuple : Digits.Tuple J z
  test : ∀ i, ∀ w : Formal (ZMod p), w.Valid tag → w.eval z = 0 →
    ∀ j, w.length ≤ 2^j →
      Stack.Test W (j+1+J) (project g i) D.a (fun h => (family F i).P (D.c h)) (q • w)

variable {D} in
def Witness.at_entry (M : Witness D J) (i : Fin v) :
    Digits.Witness (unpack F R D i) J :=
  ⟨M.q,M.r,M.z,M.tag,M.lo,M.hi,M.tuple,M.test i⟩

theorem witness :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p d e v : ℕ} [NeZero p], 2 ≤ n → e ≤ n →
      p ≤ 2^(n^2+1) → v*d ≤ 2^(48*n) →
    ∀ {I : Type} [Fintype I] [AddCommGroup I] {W : Vec d} {g : I → ZMod p → Vec v}
      {F : Family n W e g} {K m s : ℕ} {R : Rows s W g} (D : Bundle F R m K),
      Nonempty (Witness D (C*n)) := by
  obtain ⟨C,hC,h⟩ := array
  refine ⟨9*C+9*C,by omega,?_⟩
  intro n p d e v _ hn he hp hd I _ _ W g F K m s R D
  have ha := h hn he hp hd (g:=fun i => g (D.a i)) (fun i => F.row (D.a i))
  have hc := h hn he hp hd (g:=fun i => F.P (D.c i)) (fun i => F.reg (D.c i))
  obtain ⟨q,r,z,u,hq,hq',hz,ht⟩ := ha.join hc
  rw [add_mul]
  refine ⟨⟨q,r,z,u,hq,hq',hz,?_⟩⟩
  intro i w hv hw j hj t
  have hh := ht w hv hw j hj
  exact ⟨by rw [Formal.eval_nsmul];exact hh (Sum.inl (t,i)),
    by rw [Formal.eval_nsmul];exact hh (Sum.inr (t,i))⟩

#print axioms witness
end Cyclic.Orders.Joint.CommonTest
end
