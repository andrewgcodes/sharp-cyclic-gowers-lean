import OrdersMixedGuideRead

/-! After the two suffix values are fixed, compare
the three chosen word pairs with the compatible unary values.
Only the three role tests and the common base test are used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Guide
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
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}

section
open NearFour.Three (box_add)

lemma sum (hn : 1 ≤ n) {u : Slot p j}
    (h : BaseTest n e Y U s t u 0) (hs : Side e B U s t u 0)
    (ht : Side e B U t u s 0) (hu : Side e B U u s t 0) (i : Fin B.m) :
    IBox (e+6) U (chosen B s i + chosen B t i + chosen B u i) := by
  have hh := joint h hn hs ht hu i 1 (B.pos i)
  have hz : (reference n Y ((1:ℕ) • B.v i)).eval (0 : ZMod p → ℝ) = 0 := by
    simp [Formal.eval]
  rw [hz,sub_zero] at hh
  have h₁ := height hn hs.usable hs.check i
  have h₂ := height hn ht.usable ht.check i
  have h₃ := height hn hu.usable hu.check i
  have h₄ := box_add (box_add h₁ h₂) (h₃.mono (Nat.le_succ _))
  convert box_add hh (h₄.mono (by omega : e+2 ≤ e+5)) using 1
  unfold Stencil.height
  abel

#print axioms sum
end

/-! On a fixed rectangle the three simultaneous
splits work at any two suffix inputs surviving the twelve local
tests. The four possible totals supply the common generators. -/
section
open Cyclic.Orders.Joint.Mixed (Checks twin gate)
open Rect (Box Samples fixBox allCorners)

variable {f : ZMod p → ZMod p → ZMod p → ℝ}
    (D : Checks n e j b d f Y)
    (o : ZMod p) (w : Samples (ZMod p))

def frontRow (a y : ZMod p) := axis B f D.P D.Q D.R o w.1.2 a y
def nextRow (a y : ZMod p) := axis B f D.Q D.R D.P o w.2.1.2 a y
def lastRow (a y : ZMod p) := axis B f D.R D.P D.Q o w.2.2.2 a y

set_option maxHeartbeats 5000000 in
theorem rectangle (hn : 1 ≤ n)
    (h₀ : Included e (D.U o) U) (h₁ : Included e (D.U (o+w.1.1)) U)
    (h₂ : Included e (D.U (o+w.2.1.1)) U) (h₃ : Included e (D.U (o+w.2.2.1)) U)
    (a b y z : ZMod p) (hs : SplitEvent D.dummy B (fixBox o w a b))
    (hz : allCorners (gate D.E D.u D.v D.w y z) (fixBox o w a b)) :
    let c := o-a-b
    let s := leg (twin f y z) 0 D.P D.Q D.R o w.1.2 a
    Compatible n e Y U s ∧ Usable B s ∧
    ∀ i, IBox (e+6) U (frontRow (B:=B) D o w a y i - frontRow (B:=B) D o w a z i +
      (nextRow (B:=B) D o w b y i - nextRow (B:=B) D o w b z i) +
      (lastRow (B:=B) D o w c y i - lastRow (B:=B) D o w c z i)) := by
  intro c s
  let t := leg (twin f y z) 0 D.Q D.R D.P o w.2.1.2 b
  let u := leg (twin f y z) 0 D.R D.P D.Q o w.2.2.2 c
  have hab : a+b+c = o := by unfold c;abel
  have rule := D.test y z
  obtain ⟨ha,hb,hc⟩ := hz
  have hparts := hs.2
  have hr : BaseTest n e Y U s t u 0 := by
    intro i j k x hi hj hk wi wj wk wx ei ej ek
    have hh := rule a b c ha.1 i j k x hi hj hk wi wj wk wx ei ej ek
    rw [hab] at hh
    exact h₀ _ hh
  have hA : Side e B U s t u 0 := rule.side hab ha h₀ h₁ (hparts 0) rfl rfl rfl rfl
  have hB : Side e B U t u s 0 :=
    rule.next.side (show b+c+a=o by rw [← hab];abel) hb h₀ h₂ (hparts 1) rfl rfl rfl rfl
  have hC : Side e B U u s t 0 :=
    rule.next.next.side (show c+a+b=o by rw [← hab];abel) hc h₀ h₃ (hparts 2) rfl rfl rfl rfl
  refine ⟨hA.check,hA.usable,fun i => ?_⟩
  have h := sum hn hr hA hB hC i
  unfold s t u at h
  rw [twin_axis,twin_axis,twin_axis] at h
  exact h

#print axioms rectangle
end

end Cyclic.Orders.Joint.Guide
end
