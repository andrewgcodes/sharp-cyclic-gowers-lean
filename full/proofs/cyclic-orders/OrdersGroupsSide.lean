import OrdersGroupsDefs

/-! The scalar side identities at prescribed replacement
points. The four inclusions are specified first, so they can be
reused verbatim on all coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Groups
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

open CommonTest (Laws)
open Batch (project)
open Cyclic.Orders.NearFour.PairProof
open Rect (fixBox Samples)
open Cube (pr_mono)
variable {v h : ℕ} {F : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}
  {B : AxisFamily n Y} {U : Vec d}


theorem side {F : ZMod p → ZMod p → ℝ} (h : NearFour.TripleTest j l e d F Y)
    (hn : 1 ≤ n) (hl : 4*n ≤ l)
    (v : ZMod p) (w : Samples (ZMod p)) (U : Vec (d+d+d+d))
    (h₀ : Included e (h.U v) U) (h₁ : Included e (h.U (v+w.1.1)) U)
    (h₂ : Included e (h.U (v+w.2.1.1)) U) (h₃ : Included e (h.U (v+w.2.2.1)) U)
    (hp : eps n ≤ pr (fun z : ZMod p × ZMod p => SplitEvent h B (fixBox v w z.1 z.2))) :
    ∃ R : Surface j e B F U, R.E = (fun z => SplitEvent h B (fixBox v w z.1 z.2)) ∧
      ∀ a, (R.s a).own = h.tag₁ a := by
  let s := leg F h.N h.tag₁ h.tag₂ h.tag₃ v w.1.2
  let t := leg F h.N h.tag₂ h.tag₃ h.tag₁ v w.2.1.2
  let u := leg F h.N h.tag₃ h.tag₁ h.tag₂ v w.2.2.2
  let K := fun i (k : ℕ) => (reference n Y (k • B.v i)).eval (h.N v)
  refine ⟨⟨v,s,fun _ => rfl,values B t,values B u,K,_,hp,?_⟩,rfl,fun _ => rfl⟩
  intro a b hz
  let c := v-a-b
  have hab : a+b+c = v := by unfold c; abel
  have rule := lawAt h hl
  obtain ⟨⟨ha,hb,hc⟩,hparts⟩ := hz
  have hr : BaseTest n e Y U (s a) (t b) (u c) (h.N v) := by
    intro i j k x hi hj hk wi wj wk wx ei ej ek
    have hh := rule a b c ha.1 i j k x hi hj hk wi wj wk wx ei ej ek
    rw [hab] at hh
    exact h₀ _ hh
  have hA : Side e B U (s a) (t b) (u c) (h.N v) :=
    rule.side hab ha h₀ h₁ (hparts 0) rfl rfl rfl rfl
  have hB : Side e B U (t b) (u c) (s a) (h.N v) :=
    rule.next.side (show b+c+a=v by rw [← hab]; abel) hb h₀ h₂ (hparts 1) rfl rfl rfl rfl
  have hC : Side e B U (u c) (s a) (t b) (h.N v) :=
    rule.next.next.side (show c+a+b=v by rw [← hab]; abel) hc h₀ h₃ (hparts 2) rfl rfl rfl rfl
  exact ⟨hA.check,hA.usable,joint hr hn hA hB hC⟩

#print axioms side
end Cyclic.Orders.Joint.Groups
end
