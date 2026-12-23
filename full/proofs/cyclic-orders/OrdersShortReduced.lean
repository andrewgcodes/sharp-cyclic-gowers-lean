import OrdersShortGradedTest

/-! A layer character annihilating the basic commutators of its
weight has a multiplication defect of strictly lower weighted degree.
The two level lemmas also apply to arbitrary, non-axial elements. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Test
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
variable (L : Test G)

theorem reduced :
    Cross G.w (L.k-1) (fun x y => pairing L.l (G.mul x y) -
      (pairing L.l x + pairing L.l y)) := by
  obtain ⟨M⟩ := graded_exists G
  simpa only [L.graded_add M] using L.graded_remainder M

theorem add_level {a b : ℕ} {x y : Vec d} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (he : L.k ≤ a+b) (hx : G.level a x) (hy : G.level b y) :
    pairing L.l (G.mul x y) = pairing L.l x + pairing L.l y :=
  sub_eq_zero.mp (G.cross_vanish L.reduced hx hy (by omega))

theorem kills_high {a b : ℕ} {x y : Vec d} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : L.k ≤ a+b) (hx : G.level a x) (hy : G.level b y) :
    pairing L.l (G.comm x y) = 0 := by
  rw [← L.comm_cost he hx hy,L.add_level ha hb he hx hy,
    L.add_level hb ha (by omega) hy hx,add_comm,sub_self]

theorem kills_level {a b : ℕ} {x y : Vec d} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : a+b = L.k) (hx : G.level a x) (hy : G.level b y) :
    pairing L.l (G.comm x y) = 0 :=
  L.kills_high ha hb he.ge hx hy

#print axioms reduced
#print axioms add_level
#print axioms kills_level
end Cyclic.Orders.Nil.Balance.Test
end
