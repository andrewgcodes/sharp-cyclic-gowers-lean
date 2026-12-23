import OrdersFlagBoxDefs
import OrdersMomentsFlagDefs
import OrdersOrderedFlagDefs

/-! The same estimated realization applies to arbitrary unit
multipliers on the predictor alphabet. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour
open scoped Classical BigOperators
set_option autoImplicit false

def Masked (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p m k : ℕ} [NeZero p], 2 ≤ n → m ≤ n →
    ∀ (U : Fin m → ZMod p) {j : ZMod p → ℝ} {u : ZMod p → Sharp.Z m}
      {γ : Fin k → ZMod p} {V : Finset (Sharp.Z m)} {ρ : ZMod p → Sharp.Z m → ℝ}
      {w : ZMod p → ℝ} {D : Finset (Sharp.Z m)}, Patch U ((2:ℝ)^n) j →
      Predictor n u γ V ρ w D → ∀ (P : Form r m) (α : ↥V → ℂ), (∀ v, ‖α v‖ = 1) →
        Observation (r+1) C (C*n^r) (C*n)
          (fun x => (j x:ℂ) * ∑ v : ↥V, (ρ x v.val : ℂ) *
            (Gowers.e (P (fun _ => centered U x + fun a => (v.val a:ℝ))) * α v))

end Cyclic.Orders.Flag
end
