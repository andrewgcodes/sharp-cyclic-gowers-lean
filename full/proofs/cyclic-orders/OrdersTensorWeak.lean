import OrdersTensorChanged

/-! Each tested integer change is invisible modulo
one. No size bound on the integral retraction or on the
true real residues is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Retraction Tube shear turns)
open NearFour.Exact.KernelGrid (cast cast_surj)
open Refine (shadow)
variable {S} (P : ∀ i, Submodule ℝ (Vec (S.newWidth i))) (R : ∀ i, Retraction (P i))
variable [NeZero p] {γ : Fin S.d → ZMod p} {l : Vec (S.q+S.width) →ₗ[ℝ] ℝ}


def Sheet.Annihilates (γ : Fin S.d → ZMod p) (l : Vec (S.q+S.width) →ₗ[ℝ] ℝ) :=
  ∀ i (z : Fin (S.newWidth i) → ℤ), cast (S.newWidth i) z ∈ P i → ev (S.frequency l γ i) z = 0

lemma Sheet.Bounded.invisible (h : S.Bounded D n r q a)
    (hγ : S.Characters γ) (hl : ∀ y, integral y → ∃ z : ℤ, l y = z)
    (hk : Sheet.Annihilates P γ l) {x : Point (ZMod p)} (hx : D x) :
    ∃ z : ℤ, (l.comp (shear S.mixedTop)) (S.mixedInput x - S.repaired P R x) = z := by
  have he : turns ((l.comp (shear S.mixedTop)) (S.mixedInput x - S.repaired P R x)) = 0 := by
    rw [S.turn_sum l hl _ (h.old_change P R hx)]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨z,hz,hw⟩ := h.new_change P R hx i
    rw [S.action_eval l γ hγ _ i (entry i x) z hw,hk i z hz,zero_mul,map_zero]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hz
  exact ⟨z,hz.symm⟩

#print axioms Sheet.Bounded.invisible

end Cyclic.Orders.Joint.Response
end
