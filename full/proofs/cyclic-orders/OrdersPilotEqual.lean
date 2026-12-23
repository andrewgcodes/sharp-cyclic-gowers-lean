import OrdersPilotSection

/-! The partner identity on the actual partial domain. The
witness for the extra ordinary equations is allowed to use the
whole stacked tuple. -/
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

def Star (E : Point (ZMod p) → Prop) (a : ZMod p) (j : Written p) (b : ZMod p) :=
  ∀ i, E (a,b,j.1 i)

def Measure (q : ZMod p → ZMod p → V) (a : ZMod p) (j : Written p) :=
  Slots j.1 j.2 (q a)

omit [Module ℝ V] in
lemma partner_equal {D : Point (ZMod p) → Prop} {q : ZMod p → ZMod p → V}
    {u : Pattern (ZMod p) k} {a b x : ZMod p}
    (hq : Separate (Response.sndDom D) q) (h : Incidence D u (a,b,x)) (i : Fin k) :
    q a x + q (u i).2 x = q (partner a u i) x + q (u i).1 x := by
  have hh := h.2 i
  exact hq.2 x _ _ _ _ ⟨b,h.1⟩ ⟨b,hh.2.2⟩ ⟨b,hh.1⟩ ⟨b,hh.2.1⟩
    (by rw [partner,sub_add_cancel])

omit [Module ℝ V] in
theorem same_input {D E : Point (ZMod p) → Prop} {q : ZMod p → ZMod p → V}
    {u : Pattern (ZMod p) k} {a b : ZMod p} {j : Written p}
    (hq : Separate (Response.sndDom D) q)
    (hs : ∀ z, E z → Incidence D u z)
    (h : Star E a j b) (hw : eval (anchor u q ∘ j.1) j.2 = 0) (i : Fin k) :
    Measure q a j = Measure q (partner a u i) j := by
  obtain ⟨h₁,h₂⟩ := sections_zero u q j.1 j.2 hw i
  have he : (fun t => q a (j.1 t) - q (partner a u i) (j.1 t)) =
      fun t => q (u i).1 (j.1 t) - q (u i).2 (j.1 t) := by
    funext t
    have H := partner_equal hq (hs (a,b,j.1 t) (h t)) i
    rw [sub_eq_sub_iff_add_eq_add,H,add_comm (q (partner a u i) _)]
  have H := congrArg (fun f => eval f j.2) he
  simp only [eval,smul_sub,sum_sub_distrib] at H
  apply sub_eq_zero.mp
  exact H.trans ((congrArg₂ (· - ·) h₁ h₂).trans (sub_zero _))

#print axioms same_input
end Pilot
end Cyclic.Orders.Joint
end
