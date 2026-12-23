import OrdersPinMarked
import OrdersNetworkFlagPair

/-! The fifth-order test follows from local comparisons on the
covered triples and approximation of a single integrated kernel.
All powers are fixed before the modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X der)
open Sharp (eps)
variable {G I : Type} [AddCommGroup G] [Fintype I] {p r : ℕ} [NeZero p]

def readings (S : X p r → I → Finset (ZMod p)) (x : X p r → I → ZMod p → G)
    (V : X p r → I → ZMod p → ℂ) (h : X p r) (i : I) :=
  coeffTest (S h i) (x h i) 4 (V h i)

theorem gain (μ : X p r → Law I) (S : X p r → I → Finset (ZMod p))
    (x : X p r → I → ZMod p → G) (V : X p r → I → ZMod p → ℂ)
    (f : ZMod p → ℂ) (ξ : X p r → ZMod p) (E : X p r → I → Prop)
    {σ δ D κ ε β : ℝ}
    (hσ : σ ≤ 𝔼 h, (μ h).probability (E h)) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hβ : 0 ≤ β) (hgain : β ≤ κ^10 / D^4 - 4*ε)
    (hc : ∀ h i, 0 < (μ h).mass i → E h i →
      δ ≤ ‖hat (der f h) (ξ h)‖^2 ∧ Chain (S h i) (x h i) (V h i) (ξ h) D κ ε) :
    ∃ b, σ*(δ*β) ≤ ‖𝔼 u, avg f u * test (integrate μ (readings S x V)) b u‖ := by
  refine select E (mul_nonneg hδ hβ) hσ fun h i hi => ?_
  split
  next he =>
    obtain ⟨hm,h⟩ := hc h i hi he
    exact selected_gain _ _ _ _ _ _ hm hβ (hgain.trans (h.gain hD hκ hε))
  exact positive _ _ _ _ _ _

theorem taper {f : ZMod p → ℂ} (hf : Bdd f) (g g' : X p r → ℂ)
    {η δ : ℝ} (hη : η ≤ ‖𝔼 u, avg f u * g u‖)
    (hδ : (𝔼 u, ‖g u - g' u‖) ≤ δ) :
    η - δ ≤ ‖𝔼 u, avg f u * g' u‖ := by
  apply sub_le_iff_le_add.mpr
  apply hη.trans
  rw [add_comm]
  apply (norm_le_norm_sub_add _ (𝔼 u, avg f u * g' u)).trans
  apply add_le_add _ le_rfl
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans
    ((expect_le_expect fun u _ => ?_).trans hδ)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Flag.BoxSmooth.avg_bdd hf u)

#print axioms gain
#print axioms taper
end Cyclic.Orders.Joint.Pin
end
