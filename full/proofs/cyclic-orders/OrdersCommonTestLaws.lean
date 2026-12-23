import OrdersCommonTestPair

/-! A tuple of scalar tests sharing a single event,
the three unary tag maps, and the progression at each total. -/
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
variable {p n v j l d r k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



structure Laws (j l e d : ℕ) (g : ZMod p → ZMod p → Vec v) (Y : ZMod p → Vec r) where
  E : Drop.Trio (ZMod p) → Prop
  pop : eps j ≤ pr E
  one : ZMod p → ZMod p → Idx j
  two : ZMod p → ZMod p → Idx j
  three : ZMod p → ZMod p → Idx j
  U : ZMod p → Vec d
  test : ∀ a b c, E (a,b,c) → ∀ i j k w : Formal (ZMod p),
    i.Valid (one a) → j.Valid (two b) → k.Valid (three c) →
    i.length ≤ 2^l → j.length ≤ 2^l → k.length ≤ 2^l → w.length ≤ 2^l →
    i.eval Y = w.eval Y → j.eval Y = w.eval Y → k.eval Y = w.eval Y →
    ∀ t, IBox e (U (a+b+c))
      (i.eval (project g t a) + j.eval (project g t b) + k.eval (project g t c))

variable {g : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}

def Laws.entry (Q : Laws j l e d g Y) (t : Fin v) :
    NearFour.TripleTest j l e d (project g t) Y where
  E := Q.E
  pop := Q.pop
  tag₁ := Q.one
  tag₂ := Q.two
  tag₃ := Q.three
  U := Q.U
  N _ _ := 0
  test := by
    intro a b c h i j k w hi hj hk li lj lk lw ei ej ek
    rw [show w.eval (fun _ => (0:ℝ)) = 0 by simp [Formal.eval],sub_zero]
    exact Q.test a b c h i j k w hi hj hk li lj lk lw ei ej ek t

def mul (q : ℕ) (g : ZMod p → ZMod p → Vec v) (x t : ZMod p) := q • g x t

lemma effect (q : ℕ) (g : ZMod p → ZMod p → Vec v) (x : ZMod p) (t : Fin v)
    (w : Formal (ZMod p)) : w.eval (project (mul q g) t x) = q • w.eval (project g t x) := by
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun a => q • a) (fun a b => smul_add _ a b)
  exact Formal.eval_map w L (project g t x)

#print axioms effect
end Cyclic.Orders.Joint.CommonTest
end
