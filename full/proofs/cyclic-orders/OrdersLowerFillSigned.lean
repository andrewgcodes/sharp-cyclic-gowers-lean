import OrdersLowerFillCarry

/-! Opposite signs cancel at equal size. An excess of either sign
is then reduced to positive addition by at most two associators. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive.Binary
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℚ V] {B : Balls V} {E : Pair ℤ V} {D N : ℕ}
  (h : Binary B D (2^N) E) (hB : Short.Lift.Stable B)
include h hB

lemma diff {x y : ℤ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 2^N) :
    B.near ((30*(N+1)^2+2)*D) (E x (-y)) := by
  have hc := h.assoc (x-y) y (-y) (by unfold InRange; omega)
    (by unfold InRange; omega) (by unfold InRange; omega)
  rw [Primitive.assoc,sub_add_cancel,h.inverse,add_neg_cancel] at hc
  have h0 := h.zero (x-y) (by unfold InRange; omega)
  have hp := h.positive hB N (x := x-y) (y := y) (by omega) hy (by omega) (by omega)
    (by omega) (by omega)
  refine B.mono ?_ (change_near (B.triangle hc (B.minus h0 hp)) (by abel))
  exact le_of_eq (by ring)

lemma mixed {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2^N) (hy' : y ≤ 2^N) :
    B.near ((30*(N+1)^2+4)*D) (E x (-y)) := by
  rcases le_total y x with he|he
  · exact B.mono (Nat.mul_le_mul_right _ (by omega)) (h.diff hB hy he hx')
  have hc := h.assoc x (-y) y (by unfold InRange; omega)
    (by unfold InRange; omega) (by unfold InRange; omega)
  rw [Primitive.assoc,neg_add_cancel,h.sym (-y) y,h.inverse,h.sym (x + -y) y,
    show x + -y = -(y-x) by omega] at hc
  have h0 := h.zero x (by unfold InRange; omega)
  have hp := h.diff hB (x := y) (y := y-x) (by omega) (by omega) hy'
  refine B.mono ?_ (change_near (B.triangle hc (B.minus h0 hp)) (by abel))
  exact le_of_eq (by ring)

theorem signed {x y : ℤ} (hx : InRange (2^N) x) (hy : InRange (2^N) y) :
    B.near ((30*(N+1)^2+4)*D) (E x y) := by
  unfold InRange at hx hy
  rcases le_total 0 x with hx₀|hx₀ <;> rcases le_total 0 y with hy₀|hy₀
  · exact B.mono (Nat.mul_le_mul_right _ (by omega))
      (h.positive hB N hx₀ hy₀ hx.2 hy.2 hx.2 hy.2)
  · simpa only [neg_neg] using h.mixed hB hx₀ (neg_nonneg.mpr hy₀) hx.2 (by omega)
  · rw [h.sym]
    simpa only [neg_neg] using h.mixed hB hy₀ (neg_nonneg.mpr hx₀) hy.2 (by omega)
  have hc := h.rearrange (x := x) (y := y) (z := -x) (w := -y)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
  rw [swap,← neg_add,h.inverse,h.inverse,h.inverse,add_neg_cancel,add_neg_cancel,h.diag _ le_rfl] at hc
  have hp := h.positive hB N (x := -x) (y := -y) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  refine B.mono ?_ (change_near (B.minus hc hp) (by abel))
  exact le_of_eq (by ring)

#print axioms signed
end Cyclic.Orders.Agreement.Primitive.Binary
end
