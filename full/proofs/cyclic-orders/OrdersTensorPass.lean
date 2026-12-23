import OrdersTensorWeak

/-! Recover the desired congruence against each
integral probe that annihilates the weak spaces. The same
real representative is used for every such test. -/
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


theorem Sheet.Realized.pass {G : Point (ZMod p) → Vec (S.q+S.width)}
    (hG : S.Realized D F n G) (h : S.Bounded D n r q a)
    (hγ : S.Characters γ) (hl : ∀ y, integral y → ∃ z : ℤ, l y = z)
    (hk : Sheet.Annihilates P γ l) {x : Point (ZMod p)} (hx : D x) :
    ∃ z : ℤ, l (G x) - l (Reclose.model S.mixedTop (S.bare x) (S.repaired P R x)) = z := by
  obtain ⟨a,ha⟩ := hl _ (hG x hx).2.2
  obtain ⟨b,hb⟩ := h.invisible P R hγ hl hk hx
  refine ⟨a+b,?_⟩
  rw [Int.cast_add,← ha,← hb,LinearMap.comp_apply,← map_add,← map_sub]
  apply congrArg l
  unfold Reclose.model
  rw [map_sub]
  abel

#print axioms Sheet.Realized.pass

end Cyclic.Orders.Joint.Response
end
