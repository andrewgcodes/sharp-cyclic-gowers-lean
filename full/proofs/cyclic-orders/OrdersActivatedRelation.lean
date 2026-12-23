import OrdersActivated

/-! Every short signed relation of the activated measurements
represents one of the admissible clocks. Its evaluation belongs
to the subgroup, for every argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space real step)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Pilot (Star Measure)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} {X : Q.Clocks W k}
  {A J K t b : ℕ} {E : Point (ZMod p) → Prop}

namespace Active
variable {Y : X.Both A J K t b E} {i : Fin 3} {a c : Point (ZMod p)}
    {I : Type} [Fintype I]

theorem measured_relation (hE : ∀ z, E z → Q.D z)
    (e : I → Active Y i (label i c) (label i a)) (w : I → ℤ)
    (hw : cost w ≤ 2^(A*t^b)) (he : eval (fun j => (e j).value) w = 0) :
    Probe.admissible Q i c a (2^(B.length+(l+1)+1+1)) (Y.S i) (A*t^b)
      (eval (fun j => (e j).clock) w) :=
  ⟨I,inferInstance,fun j => (e j).value,w,fun j => (e j).clock,hw,he,
    fun j => (e j).mem,fun j => (e j).first_label,fun j => (e j).second_label,
    fun j => (e j).test hE,rfl⟩

theorem evaluation (hE : ∀ z, E z → Q.D z)
    (e : I → Active Y i (label i c) (label i a)) (w : I → ℤ)
    (hw : cost w ≤ 2^(A*t^b)) (he : eval (fun j => (e j).value) w = 0)
    (v : ZMod p) :
    eval (fun j => (e j).clock v) w ∈
      Probe.generated (Probe.allRelations Q i c a (2^(B.length+(l+1)+1+1)) (Y.S i) (A*t^b)) := by
  have h := measured_relation (a:=a) (c:=c) hE e w hw he
  exact AddSubgroup.subset_closure ⟨(⟨_,h⟩,v),Probe.evaluate (fun j => (e j).clock) w v⟩

#print axioms evaluation
end Active
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
