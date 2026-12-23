import OrdersOrderedExtend
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Cube
variable {Y : Type} [AddCommGroup H] [Fintype H] [Fintype Y] [Nonempty Y]

def sumPair : (Y × H) × H ≃ Y × H × H where
  toFun z := (z.1.1, z.2, z.1.2 - z.2)
  invFun z := ((z.1,z.2.1 + z.2.2),z.2.1)
  left_inv z := by simp
  right_inv z := by simp

def sumQuad : (H × H × H) × Y ≃ (Y × H) × H × H where
  toFun z := ((z.2,z.1.1 + z.1.2.1),z.1.1,z.1.2.2)
  invFun z := ((z.2.1,z.1.2 - z.2.1,z.2.2),z.1.1)
  left_inv z := by simp
  right_inv z := by simp

theorem many_quads (k : H → H → Ordered.Idx l) (P : H → Y → Prop)
    (hl : 1 ≤ l) (h : eps l ≤ pr (fun z : H × Y => P z.1 z.2)) :
    eps (12*l) ≤ pr (fun q : H × H × H =>
      k q.1 q.2.1 = k q.2.2 (q.1+q.2.1-q.2.2) ∧ eps (12*l) ≤ pr (fun y =>
        P q.1 y ∧ P q.2.1 y ∧ P q.2.2 y ∧ P (q.1+q.2.1-q.2.2) y)) := by
  have h1 : eps l ≤ pr (fun z : Y × H => P z.2 z.1) :=
    h.trans (pr_bij (Equiv.prodComm Y H) (fun z => P z.1 z.2)).ge
  obtain ⟨i,hi⟩ := freeze_tag (fun z : Y × H × H => k z.2.1 z.2.2) (pr_collide h1)
  let R := fun z : (Y × H) × H =>
    k z.2 (z.1.2-z.2) = i ∧ P z.2 z.1.1 ∧ P (z.1.2-z.2) z.1.1
  have h2 : eps (2*l+l) ≤ pr R :=
    hi.trans (pr_bij sumPair (fun z : Y × H × H =>
      k z.2.1 z.2.2 = i ∧ P z.2.1 z.1 ∧ P z.2.2 z.1)).ge
  let Q := fun z : (H × H × H) × Y =>
    (k z.1.1 z.1.2.1 = i ∧ P z.1.1 z.2 ∧ P z.1.2.1 z.2) ∧
    (k z.1.2.2 (z.1.1+z.1.2.1-z.1.2.2) = i ∧ P z.1.2.2 z.2 ∧ P (z.1.1+z.1.2.1-z.1.2.2) z.2)
  have h3 : eps (2*(2*l+l)) ≤ pr Q := by
    have hh := (pr_collide h2).trans (pr_bij sumQuad (fun z : (Y × H) × H × H =>
      R (z.1,z.2.1) ∧ R (z.1,z.2.2))).ge
    simpa only [sumQuad,Equiv.coe_fn_mk,R,add_sub_cancel_left] using hh
  have h4 := prune_both (by omega) h3
  rw [show 2*(2*(2*l+l)) = 12*l by omega] at h4
  refine h4.trans (pr_mono ?_)
  intro q hq
  obtain ⟨_,hy⟩ := pr_exists ((eps_pos _).trans_le hq)
  exact ⟨hy.1.1.trans hy.2.1.symm,hq.trans
    (pr_mono fun y hy => ⟨hy.1.2.1,hy.1.2.2,hy.2.2⟩)⟩

end Cyclic.Orders.Ordered
end
