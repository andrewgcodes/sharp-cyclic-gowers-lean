import OrdersPlanePrices

/-! Each bound is a sum of fixed multiples of the input
budgets. Record this before specializing the schedule. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}
open Cyclic.Orders.Joint.Scale
namespace Under
variable {A : Stage H (u*H)} {D : Stage 1 (u*1)} (h : Under A D)
include h

lemma error : affordable H (Plan.error A.P A.N H) (Plan.error D.P D.N 1) := by
  apply affordable.plus
  · exact (h.P.left _).plus (h.N.left _)
  have hh : affordable H H 1 := by simp [affordable]
  exact ((h.N.left _).plus (hh.left _)).plus (same h.positive _)

lemma second : affordable H (Plan.second A.P A.N H (u*H) A.s)
    (Plan.second D.P D.N 1 (u*1) D.s) := by
  unfold Plan.second secondCost pairCost pairError
  exact (((((h.origin.plus h.error).plus ((h.s.left 94).left 20)).plus
        ((h.s.left 1040706).plus (same h.positive 12))).plus
        (((h.s.left 1500000).plus h.error).plus (same h.positive 50))).plus (same h.positive 2))

lemma scale : affordable H A.scale D.scale := by
  have hi := h.input
  have h₁ := h.b₁
  have h₂ := h.b₂
  have hp := h.P
  have hn := h.N
  have hs := h.s
  have hh : affordable H H 1 := by simp [affordable]
  unfold Stage.scale denBits totalBits den finalDen remaining pairCost
  repeat' first | assumption | apply affordable.plus | apply affordable.left | apply same h.positive

lemma cut : affordable H A.cut D.cut := by
  have hi := h.input
  have h₁ := h.b₁
  have h₂ := h.b₂
  have hu := h.origin
  have hn := h.N
  have hs := h.s
  unfold Stage.cut lowBits cutoffBits enlargeCost remaining
  repeat' first | assumption | apply affordable.plus | apply affordable.left | apply same h.positive

lemma bits : affordable H A.bits D.bits := by
  have hc := same h.positive
  have hh : affordable H H 1 := by simp [affordable]
  have i := h.input
  have j := h.b₁.plus (i.plus (hc 1))
  have k := h.b₂.plus (j.plus (hc 1))
  have o := ((h.N.left 3025).plus (hh.left 8)).plus (hc 7)
  have t := ((h.s.left 2000000).plus h.error).plus (hc 100)
  have r := (((i.plus (hc 1)).left 48).plus h.error).plus (hc 7)
  have s := (((j.plus (hc 1)).left 48).plus h.second).plus (hc 7)
  have l := ((((k.left 2).plus (hc 1)).left 4).plus h.second).plus (hc 6)
  exact (o.plus t).plus ((r.plus s).plus l)

set_option maxHeartbeats 2200000 in
lemma width {l l' : ℕ} (hl : affordable H l l') : affordable H (A.width l) (D.width l') := by
  have hc := same h.positive
  have i := h.input
  have j := h.b₁.plus (i.plus (hc 1))
  have k := h.b₂.plus (j.plus (hc 1))
  have a := h.b₁.plus ((i.plus (hc 1)).left 36)
  have b := h.b₂.plus ((j.plus (hc 1)).left 36)
  have c := ((k.left 2).plus (hc 1)).left 3
  have e₁ := (((i.plus (hc 1)).left 12).plus h.origin).plus (hc 12)
  have e₂ := (((j.plus (hc 1)).left 12).plus h.origin).plus (hc 12)
  have e₃ := (((k.plus (hc 1)).left 12).plus h.origin).plus (hc 12)
  have f₁ := (h.origin.plus ((e₁.right 2).right 10)).plus
    (((((i.plus (hc 1)).left 36).plus h.error).plus (hc 4)).plus h.b₁)
  have f₂ := (h.origin.plus ((e₂.right 2).right 10)).plus
    (((((j.plus (hc 1)).left 36).plus h.second).plus (hc 4)).plus h.b₂)
  have f₃ := (((((c.plus h.second).plus (hc 3)).plus h.origin).plus (e₃.left 20)).plus (hc 10)).plus (hc 1)
  have first := ((c.plus b).plus ((h.s.left 1040706).plus (hc 12))).plus f₁
  have t := ((first.plus ((c.plus a).plus f₂)).plus ((a.plus b).plus f₃)).plus (hc 2)
  exact (((((h.b₁.plus h.b₂).plus h.origin).plus t).plus h.origin).plus hl).plus (hc 2)

end Under
#print axioms Under.width
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
