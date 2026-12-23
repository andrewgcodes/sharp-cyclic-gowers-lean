import OrdersPilotPool
import OrdersClockReturn

/-! Freeze the two reference sections at every sampled shift.
The two families are read together as a single vector. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Response (Point Written Ends Ten Slots Letter Readable)
namespace Pilot
variable {p n k b : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

def Incidence (E : Point (ZMod p) → Prop) (u : Pattern (ZMod p) k)
    (z : Point (ZMod p)) := record (fun a => E (a,z.2)) z.1 u

def anchor (u : Pattern (ZMod p) k) (q : ZMod p → ZMod p → V) (x : ZMod p) :=
  ((fun i => q (u i).1 x),(fun i => q (u i).2 x))

def last (p : ℕ) := Response.rot (ZMod p)

omit [Module ℝ V] in
lemma section_freiman {D E : Point (ZMod p) → Prop}
    {q : ZMod p → ZMod p → V} {u : Pattern (ZMod p) k}
    (hq : Separate (Response.sndDom D) q)
    (h : ∀ z, E z → Incidence D u z) :
    Freiman (Response.axisDom (last p) E) (anchor u q) := by
  have he (x) (hx : Response.axisDom (last p) E x) (i : Fin k) :
      Response.sndDom D ((u i).1,x) ∧ Response.sndDom D ((u i).2,x) := by
    obtain ⟨⟨a,b⟩,hz⟩ := hx
    have hh := (h (a,b,x) hz).2 i
    exact ⟨⟨b,hh.2.1⟩,⟨b,hh.2.2⟩⟩
  intro x y z t hx hy hz ht e
  exact Prod.ext (funext fun i => hq.1 (u i).1 x y z t (he x hx i).1 (he y hy i).1
    (he z hz i).1 (he t ht i).1 e)
    (funext fun i => hq.1 (u i).2 x y z t (he x hx i).2 (he y hy i).2
      (he z hz i).2 (he t ht i).2 e)

omit [Fact (Nat.Prime p)] [Module ℝ V] in
theorem sections_zero (u : Pattern (ZMod p) k) (q : ZMod p → ZMod p → V)
    (x : Ends p) (w : Ten → ℤ) (h : eval (anchor u q ∘ x) w = 0)
    (i : Fin k) : Slots x w (q (u i).1) = 0 ∧ Slots x w (q (u i).2) = 0 := by
  constructor
  · simpa only [Slots,eval,Function.comp_apply,anchor,Prod.fst_sum,Prod.smul_fst,Prod.fst_zero,
      Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun (congrArg Prod.fst h) i
  simpa only [Slots,eval,Function.comp_apply,anchor,Prod.snd_sum,Prod.smul_snd,Prod.snd_zero,
    Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun (congrArg Prod.snd h) i

#print axioms section_freiman
#print axioms sections_zero
end Pilot
end Cyclic.Orders.Joint
end
