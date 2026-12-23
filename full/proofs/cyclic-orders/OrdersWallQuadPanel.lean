import OrdersWallQuadCoordinates

/-! Two varied axes and a fixed third axis. Only the order
of the two free entries in the complementary pair can change. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan.Packet
open TripleSlope (entry companion)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p : ℕ} {i j l : Fin 3}

structure Panel (i j l : Fin 3) (z : ZMod p) (X : ZMod p → ZMod p → Point (ZMod p)) : Prop where
  distinct : i ≠ j ∧ j ≠ l ∧ i ≠ l
  total : ∀ r, r = i ∨ r = j ∨ r = l
  first : ∀ x y, location (X x y) i = x
  second : ∀ x y, location (X x y) j = y
  third : ∀ x y, location (X x y) l = z
  within_i : ∀ x y, companion i (X x y) = companion i (X 0 y)
  within_j : ∀ x y, companion j (X x y) = companion j (X x 0)
  across : (∀ x y, companion l (X x y) = (x,y)) ∨ (∀ x y, companion l (X x y) = (y,x))

theorem panels (z : ZMod p) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ∃ X, Panel i j l z X := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  · refine ⟨fun x y => (x,y,z),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,.inl (by intros;rfl)⟩
    intro r;fin_cases r <;> decide
  · refine ⟨fun x y => (x,z,y),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,.inl (by intros;rfl)⟩
    intro r;fin_cases r <;> decide
  · refine ⟨fun x y => (y,x,z),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,.inr (by intros;rfl)⟩
    intro r;fin_cases r <;> decide
  · refine ⟨fun x y => (z,x,y),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,.inl (by intros;rfl)⟩
    intro r;fin_cases r <;> decide
  · refine ⟨fun x y => (y,z,x),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
      by intros;rfl,by intros;rfl,.inr (by intros;rfl)⟩
    intro r;fin_cases r <;> decide
  refine ⟨fun x y => (z,y,x),⟨hij,hjl,hil⟩,?_,by intros;rfl,by intros;rfl,by intros;rfl,
    by intros;rfl,by intros;rfl,.inr (by intros;rfl)⟩
  intro r;fin_cases r <;> decide

#print axioms panels
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan.Packet
end
