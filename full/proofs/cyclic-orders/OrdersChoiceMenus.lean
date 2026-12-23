import OrdersChoicePack

/-! Quantify all menu data, with the actual bound on the shared
rank and the exact size of the digit sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)
open Menu.Plane (width factor)
namespace Scale
variable {b t A G W J H M x : ℕ}


variable {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
  {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}

def rate (A W G x K : ℕ) :=
  K * (1+18*factor A (side A W G) (codeLength A W x))

theorem menus (hb : 1 ≤ b) (ht : 2 ≤ t)
    (P : Private (A*t^b) (A*t^(b+1)) D F)
    (hh : codeLength A W x*t^(b+1) ≤ 2^(t^b))
    (hr : width (side A W G) (A*t^b) (A*t^b) (A*t^(b+1))
      (codeLength A W x*t^(b+1)) + 1 ≤ (2^(t^b))^3) :
    ∃ d ≤ cap A W G x*(t^b)^3,
      ∃ U : Menu.Draw p (t^b) (letters A W) (tags A W x) (t^(b+1)) →
        Point (ZMod p) → Fin d → V,
        (∀ σ z, P.Valid z (W*t^b) (A*t^b+3+2) (G*t^b) (t^b) σ (U σ z) (8*t^b)) ∧
        ∀ K : ℕ, K*(1+d*t) ≤ rate A W G x K*t^(2*b+2) := by
  have hH : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have hlen : codeLength A W x*t^(b+1) = sizeD A W x (t^(b+1)) := by
    rw [codeLength,sizeD,mul_assoc]
  obtain ⟨d,hd,U,hU,hK⟩ := P.lists (rangeD A W x (t^b) (t^(b+1))) hb ht
    (side_ok A W G hH) hh hr
  refine ⟨d,hd.trans (allowed ..),?_⟩
  have H : ∃ Y : Seed p (rangeD A W x (t^b) (t^(b+1))) (codeLength A W x*t^(b+1)) →
      Point (ZMod p) → Fin d → V,
      (∀ σ z, P.Valid z (W*t^b) (A*t^b+3+2) (G*t^b) (t^b) σ (Y σ z) (8*t^b)) ∧
      ∀ K : ℕ, K*(1+d*t) ≤ rate A W G x K*t^(2*b+2) := ⟨U,hU,hK⟩
  rw [hlen] at H
  exact H

#print axioms menus
end Scale
end Cyclic.Orders.Joint.Response
end
