import OrdersCoordQuantDilation
import OrdersCoordQuantLocal
import OrdersCoordQuantRaw
import OrdersLayersQuantPoly

/-! Polynomial bounds for the ordered unitriangular target.
The exponent combines the size of the monomial index set with
the triangular coordinate change for a raw model. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false

theorem unit_bound (k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d),
    G.step = k → UnitBound G ((2*((d:ℝ)+1))^C) := by
  obtain ⟨C,hC,ht⟩ := Raw.chartBound_poly_all k
  refine ⟨(k*2+2)*C,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro d G hG
  subst k
  obtain ⟨hb,hd,hm⟩ := unitRaw_bounds G
  obtain ⟨hc,he,hi⟩ := ht hb hd (unitRaw G) rfl hm
  rw [pow_mul]
  exact ⟨hc.one,hc,he,hi⟩

#print axioms unit_bound
end Cyclic.Orders.Nil.Bin
