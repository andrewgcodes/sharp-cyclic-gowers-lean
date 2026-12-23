import OrdersTripleSlopeAxes

/-! Store the three slope fits with the companion pair
explicit. An arbitrary later restriction keeps such a fit. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Return.Anchored.Plan.Packet (point)
open scoped Classical BigOperators
set_option autoImplicit false
namespace TripleSlope
variable {p d n m v a b c : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
  {π : E →+ G} {x u : ZMod p → Coeff d} {D : Point (ZMod p) → Prop}
  {f : Point (ZMod p) → G}


def Law (π : E →+ G) (n : ℕ) (x u : ZMod p → Coeff d)
    (f : Point (ZMod p) → G) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  ∃ A : ZMod p × ZMod p → Coeff d →+ G, ∃ b : ZMod p × ZMod p → Coeff d → G,
    ∀ z, D z → Close π (2^n) (f z - (A (companion i z) (x (entry i z)) +
      b (companion i z) (u (entry i z))))

theorem Law.mono {i : Fin 3} {S : Point (ZMod p) → Prop} {q : ℕ}
    (h : Law π m x u f D i) (he : ∀ z, S z → D z) (hq : q ≤ 2^n) (hh : n+m ≤ v) :
    Law π v x u (fun z => q • f z) S i := by
  obtain ⟨A,U,g⟩ := h
  refine ⟨fun k => q • A k,fun k => q • U k,fun z hz => ?_⟩
  exact (Plane.rescale q hq _ _ _ _ _ (g z (he z hz))).mono (pow_le_pow_right₀ (by norm_num) hh)

variable [NeZero p]

def Fit (π : E →+ G) (a m v : ℕ) (x u : ZMod p → Coeff d)
    (f : Point (ZMod p) → G) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  ∀ S : Point (ZMod p) → Prop, (∀ z, S z → D z) → eps v ≤ pr S →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*a) ∧
    ∃ T : Point (ZMod p) → Prop, (∀ z, T z → S z) ∧ eps (12307*a) ≤ pr T ∧
      Law π m x u (fun z => q • f z) T i

#print axioms Law.mono
end TripleSlope
end Cyclic.Orders.Joint.Response
end
