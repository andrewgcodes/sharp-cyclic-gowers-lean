import OrdersRebaseRepresentativePowers

/-! Extend the guarded signal from all inputs at once.
The decoder then agrees with it on any representative,
including products of powers of the selected generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm Based HasClock value combined jointPoint sensitivity)
variable {N p n C : ℕ} {I : Type} {U : I → Vec r} {V : I → Vec s} {w : I → ℂ}
variable {F : CubicForm r} {H : QuadraticForm s} {t t' : I} {x y : Vec (Shear.total r s)}
open ArrayLift (DyadicBound)
open Control.Period (phase_norm)
variable {A : ℕ}


theorem Common.disk (h : Common B U V w) (F : CubicForm r) (H : QuadraticForm s)
    (i : I) : ‖signal F H U V w i‖ ≤ 1 := by
  rw [signal,norm_mul,phase_norm,mul_one]
  exact (h.stable i i).1

theorem Common.compare (h : Common B U V w) (F : CubicForm r) (H : QuadraticForm s)
    (i j : I) :
    ‖signal F H U V w i - signal F H U V w j‖ ≤ sensitivity r s B *
      (combined r s).dist (jointPoint F H (U i) (V i)) (jointPoint F H (U j) (V j)) := by
  rw [norm_sub_rev]
  exact Shear.common_dist h.one (h.first i) (h.first j) (h.second i) (h.second j)
    (h.stable i j) F H

theorem Common.decoder (h : Common B U V w) (F : CubicForm r) (H : QuadraticForm s) :
    ∃ D, (combined r s).Decoder 1 (Real.sqrt 2 * sensitivity r s B) D ∧
      ∀ t x, Represents F H U V t x → D x = signal F H U V w t := by
  obtain ⟨D,hD,he⟩ := (combined r s).extend_decoder (fun i => jointPoint F H (U i) (V i))
    (signal F H U V w) (Shear.sensitivity_nonneg h.one r s) (h.disk F H) (h.compare F H)
  exact ⟨D,hD,fun t x hx => (hD.eq hx.coset).symm.trans (he t)⟩

#print axioms Common.disk
#print axioms Common.compare
#print axioms Common.decoder

end Cyclic.Orders.Joint.Rebase
end
