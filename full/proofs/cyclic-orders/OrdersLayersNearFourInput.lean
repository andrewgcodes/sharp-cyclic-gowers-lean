import OrdersLayersNearFourAxis
import OrdersGowersNearFour
import OrdersPeel

/-! The selected frequency is retained on its original argument,
with either one or two unfrozen coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {b C C' t p d : ℕ} {D : Geometry}

theorem AxisCapture.mono [NeZero p] {i : Fin (d+1)} {E E' : X p d → Prop} {ξ : X p d → ZMod p}
    (h : AxisCapture b D t C i E ξ) (hm : MonotoneGeometry D)
    (hc : C ≤ C') (he : ∀ a, E a → E' a) : AxisCapture b D t C' i E' ξ := by
  obtain ⟨U,ρ,m,R,L,hU,hp,hd,hc',hl,h⟩ := h
  exact ⟨U,ρ,m,R,L,fun a ha => he a (hU a ha),(eps_le (Nat.mul_le_mul_right _ hc)).trans hp,
    hm hd hc,hc'.trans (Nat.mul_le_mul_right _ hc),
    hl.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hc)),h⟩

theorem axis_input (hb : 1 ≤ b) (hm : MonotoneGeometry D)
    (h1 : DescriptorOne b D) (h2 : DescriptorTwo b D) : AxisInput b D := by
  intro A hA
  obtain ⟨a,ha,one⟩ := spectrum_one A hA
  obtain ⟨c,hc,two⟩ := spectrum_two A hA
  obtain ⟨C,hC,first⟩ := h1 a ha
  obtain ⟨E,hE,second⟩ := h2 c hc
  refine ⟨C+E,by omega,?_⟩
  intro t ht
  obtain ⟨P,hP⟩ := first t ht
  obtain ⟨Q,hQ⟩ := second t ht
  refine ⟨max P Q,?_⟩
  intro p d hp hlarge hd hd' i f hf F ξ hF hξ
  have hn : 2 ≤ t^b := ht.trans (Nat.le_self_pow (by omega) _)
  rcases show d = 1 ∨ d = 2 by omega with rfl|rfl
  · obtain ⟨S,hs,ht',he⟩ := one hn hf F ξ hF hξ
    have h := hP ((le_max_left _ _).trans hlarge) i S ξ ht' he
    apply h.mono hm (by omega)
    intro x hx
    have hEq : ![x 0] = x := by funext j; fin_cases j; rfl
    exact hEq ▸ hs _ hx
  obtain ⟨S,hs,ht',he⟩ := two hn hf F ξ hF hξ
  have h := hQ ((le_max_right _ _).trans hlarge) i S ξ ht' he
  apply h.mono hm (by omega)
  intro x hx
  have hEq : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
  exact hEq ▸ hs (x 0,x 1) hx

#print axioms axis_input
end Cyclic.Orders.NearFour
end
