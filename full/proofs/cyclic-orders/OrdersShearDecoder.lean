import OrdersShearGuarded

/-! Extend the scalar once from the actual orbit. The
realized model, the two heights, the cumulative layers and
the original samples all refer to the same witness. -/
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


theorem Based.decoder [NeZero N] (h : Based B u v w) (F : CubicForm r)
    (H : QuadraticForm s) :
    let M := combined r s
    let z := jointPoint F H (u 1) (v 1)
    ∃ D, M.Decoder 1 (Real.sqrt 2 * sensitivity r s B) D ∧
      ∀ x : ZMod N, D (M.orbit z x) = value F H u v w x :=
  (combined r s).extend_decoder ((combined r s).orbit (N:=N) (jointPoint F H (u 1) (v 1)))
    (value F H u v w) (sensitivity_nonneg h.one r s) (h.disk F H) (h.compare F H)

theorem Based.realize [NeZero N] (h : Based B u v w) (F : CubicForm r)
    (H : QuadraticForm s) (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2) :
    ∃ d ≤ jointBudget A*n^2, ∃ M : Nil.Model d, M.step = 3 ∧ M.Realized ∧
      M.Rationality 1 ∧ M.PresentationHeight 1 ∧ ArrayLift.IntegerLaw M ∧
      ArrayLift.SignedAxes M ∧ profile M.w 3 (jointBudget A) n ∧
      Fintype.card (Layer M.w 3) = 1 ∧
      ∃ z, M.Linear N z ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (M.pow z i)) ∧
      ∃ D, M.Decoder 1 (Real.sqrt 2 * sensitivity r s B) D ∧
        ∀ x : ZMod N, D (M.orbit z x) = value F H u v w x := by
  obtain ⟨h₁,h₂⟩ := combined_heights r s
  obtain ⟨hp,he⟩ := joint_period F H h.first h.second h.clock
  exact ⟨total r s,total_bound hn hr hs,combined r s,combined_step r s,combined_realized r s,
    h₁,h₂,combined_integer r s,combined_signed r s,combined_profile hn hr hs,
    top_card r s,jointPoint F H (u 1) (v 1),
    hp,he,h.decoder F H⟩

#print axioms Based.decoder
#print axioms Based.realize

end Cyclic.Orders.Joint.Shear
end
