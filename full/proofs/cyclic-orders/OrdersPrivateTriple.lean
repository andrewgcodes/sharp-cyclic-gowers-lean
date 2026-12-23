import OrdersPrivateFamily

/-! A point sees the three planes through it, in both
orientations. The construction depends on the point and seed
alone, and produces a common list length for capacity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Cyclic.Orders.Joint.Dilation (Seed)
open Menu (pack_three)
open Menu.Plane (width)
namespace Private
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p n m h b k l t o B K L w : ℕ}
  [Fact (Nat.Prime p)] {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}

structure Valid (P : Private n L D F) (z : Point (ZMod p)) (b k l t : ℕ)
    (σ : Seed p m h) (U : Fin w → V) (R : ℕ) : Prop where
  first : (P.first z.1).plane.Both z.2.1 z.2.2 b k l t σ U R
  second : (P.second z.2.1).plane.Both z.2.2 z.1 b k l t σ U R
  third : (P.third z.2.2).plane.Both z.1 z.2.1 b k l t σ U R

set_option maxHeartbeats 600000 in
theorem menus (P : Private n L D F) (B K m h : ℕ)
    (hK : 2 ≤ K) (hB : b+k+l+o+t+3+2*n ≤ B*K) (hh : h ≤ 2^o)
    (hr : width B n n L h + 1 ≤ (2^K)^3) :
    ∃ U : Seed p m h → Point (ZMod p) → Fin (18*width B n n L h) → V,
      ∀ σ z, P.Valid z b k l t σ (U σ z) (8*K) := by
  suffices ∀ (σ : Seed p m h) (z : Point (ZMod p)),
      ∃ U : Fin (18*width B n n L h) → V, P.Valid z b k l t σ U (8*K) by
    choose U hU using this
    exact ⟨U,hU⟩
  intro σ z
  have H {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
      (M : LocalPlane n L A q) (x y : ZMod p) :=
    M.plane.either_order (b:=b) (k:=k) (l:=l) (t:=t) x y σ B K hK hB hh M.width hr
  obtain ⟨U,hU⟩ := H (P.first z.1) z.2.1 z.2.2
  obtain ⟨W,hW⟩ := H (P.second z.2.1) z.2.2 z.1
  obtain ⟨Y,hY⟩ := H (P.third z.2.2) z.1 z.2.1
  obtain ⟨Z,h₁,h₂,h₃⟩ := pack_three U W Y (n:=18*width B n n L h) (by omega)
  exact ⟨Z,hU.extend h₁,hW.extend h₂,hY.extend h₃⟩

#print axioms menus
end Private
end Cyclic.Orders.Joint.Response
end
