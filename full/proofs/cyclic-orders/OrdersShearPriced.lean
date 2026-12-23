import OrdersShearBitCost

/-! The dimension and decoder bounds are uniform in
the modulus. The same witness keeps the full layer profile
and returns for the first time at the requested period. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open Control.Period (phase_norm)
variable {w : ZMod N → ℂ}
open ArrayLift (DyadicBound)
variable {C J : ℕ}


theorem Based.priced [NeZero N] (h : Based B u v w) (F : CubicForm r)
    (H : QuadraticForm s) (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2)
    (hB : DyadicBound n C B) :
    ∃ d ≤ jointBudget A*n^2, ∃ M : Nil.Model d, M.step = 3 ∧ M.Realized ∧
      M.Rationality 1 ∧ M.PresentationHeight 1 ∧ ArrayLift.IntegerLaw M ∧
      ArrayLift.SignedAxes M ∧ profile M.w 3 (jointBudget A) n ∧
      Fintype.card (Layer M.w 3) = 1 ∧
      ∃ z, M.Linear N z ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (M.pow z i)) ∧
      ∃ D, M.Decoder 1 ((2:ℝ)^(decoderBits A C*n)) D ∧
        ∀ x : ZMod N, D (M.orbit z x) = value F H u v w x := by
  obtain ⟨d,hd,M,hk,hM,h₁,h₂,hInt,hAxes,hp,ht,z,hz,hi,D,hD,he⟩ := h.realize F H hn hr hs
  refine ⟨d,hd,M,hk,hM,h₁,h₂,hInt,hAxes,hp,ht,z,hz,hi,D,⟨hD.1,?_⟩,he⟩
  exact fun x y => (hD.2 x y).trans
    (mul_le_mul_of_nonneg_right (decoder_bits hn hr hs hB) (M.dist_nonneg _ _))

theorem Based.orbit [NeZero N] (h : Based B u v w) (F : CubicForm r)
    (H : QuadraticForm s) (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2)
    (hB : DyadicBound n C B) :
    Joint.Orbit 3 (jointBudget A*n^2) (decoderBits A C*n) (value F H u v w) := by
  obtain ⟨d,hd,M,hk,hM,_,_,_,_,_,_,z,hz,hi,D,hD,he⟩ := h.priced F H hn hr hs hB
  exact ⟨d,hd,M,hk,hM,z,hz,hi,D,hD,he⟩

#print axioms Based.priced
#print axioms Based.orbit

end Cyclic.Orders.Joint.Shear
end
