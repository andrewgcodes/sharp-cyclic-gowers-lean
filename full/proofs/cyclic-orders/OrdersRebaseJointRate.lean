import OrdersRebaseJointRead

/-! Fix the decoder budget before choosing any modulus.
The number of inputs never appears in the Lipschitz cost. -/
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


theorem Common.priced (h : Common B U V w) (F : CubicForm r) (H : QuadraticForm s)
    (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2) (hB : DyadicBound n C B) :
    ∃ D, (combined r s).Decoder 1 ((2:ℝ)^(Shear.decoderBits A C*n)) D ∧
      ∀ t x, Represents F H U V t x → D x = signal F H U V w t := by
  obtain ⟨D,hD,he⟩ := h.decoder F H
  refine ⟨D,⟨hD.1,?_⟩,he⟩
  exact fun x y => (hD.2 x y).trans (mul_le_mul_of_nonneg_right
    (Shear.decoder_bits hn hr hs hB) ((combined r s).dist_nonneg _ _))

lemma packed_rate (hn : 1 ≤ n) (C : ℕ) :
    DyadicBound n (11+C) (2048*(2:ℝ)^(C*n)) := by
  have h₁ : DyadicBound n 11 2048 := by
    refine ⟨by norm_num,?_⟩
    rw [show (2048:ℝ) = 2^11 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hn)
  exact h₁.mul (show DyadicBound n C ((2:ℝ)^(C*n)) from ⟨by positivity,le_rfl⟩)

lemma packed_width (hn : 1 ≤ n) (hr : r ≤ C*n+5) (hs : s ≤ C*n^2+5) :
    r ≤ (C+5)*n ∧ s ≤ (C+5)*n^2 := by
  have h₂ : 1 ≤ n^2 := one_le_pow₀ hn
  rw [add_mul C 5 n,add_mul C 5 (n^2)]
  constructor <;> omega

#print axioms Common.priced
#print axioms packed_rate
#print axioms packed_width

end Cyclic.Orders.Joint.Rebase
end
