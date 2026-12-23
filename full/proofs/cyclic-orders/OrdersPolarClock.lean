import OrdersPolarMeasured
import OrdersGowersFlagOffset

/-! The external character is represented exactly by
one real coefficient of the existing clock. Including this
term leaves the displacement error unchanged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}


def withClock (i : Fin m) (V : Vec m →ₗ[ℝ] ℝ) (κ : ZMod p) : Vec m →ₗ[ℝ] ℝ :=
  V + (κ.val:ℝ) • LinearMap.proj i

variable [NeZero p]

lemma clock_shift {i : Fin m} (hi : γ i = 1) {l : Vec m} {y : ZMod p}
    (hl : Congruent γ y l) (V : Vec m →ₗ[ℝ] ℝ) (ξ κ : ZMod p) :
    ∃ z : ℤ, (ξ.val:ℝ)*y.val/p - withClock i V κ l =
      (((ξ-κ).val:ℝ)*y.val/p - V l) + z := by
  obtain ⟨c,hc⟩ := hl i
  rw [hi,one_mul] at hc
  obtain ⟨z,hz⟩ := turn_add (ξ-κ) κ y
  rw [sub_add_cancel] at hz
  refine ⟨z-(κ.val:ℤ)*c,?_⟩
  change _ - (V l + (κ.val:ℝ)*l i) = _
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hc,← hz]
  ring

theorem clock_tracks {i : Fin m} (hi : γ i = 1) (ξ κ : ZMod p)
    {B : ℝ} {V : Vec m →ₗ[ℝ] ℝ} :
    Tracks γ χ B (withClock i V κ) ξ ↔ Tracks γ χ B V (ξ-κ) := by
  constructor
  · intro h y l w hl hw
    obtain ⟨z,hz⟩ := clock_shift hi hl V ξ κ
    obtain ⟨a,ha⟩ := h y l w hl hw
    refine ⟨a-z,?_⟩
    rw [hz] at ha
    rw [Int.cast_sub]
    rw [show ∀ x a z : ℝ, x-(a-z)=x+z-a by intros;ring]
    exact ha
  intro h y l w hl hw
  obtain ⟨z,hz⟩ := clock_shift hi hl V ξ κ
  obtain ⟨a,ha⟩ := h y l w hl hw
  refine ⟨a+z,?_⟩
  rw [hz,Int.cast_add,add_sub_add_right_eq_sub]
  exact ha

#print axioms clock_shift
#print axioms clock_tracks

end Cyclic.Orders.Joint.Polarize
end
