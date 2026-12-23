import OrdersActivationInput
import OrdersFiveEndpoints
import OrdersSymbol012
import OrdersSymbol021
import OrdersSymbol120

/-! Restoring the projected periods still costs only a number
of bits linear in the prescribed polynomial horizons. -/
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

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (bits total)
open Cyclic.Orders.Joint.Probe (tolerance)

def expense (H g : ℕ) := 2*g+3*H+12

lemma pow_mono {u v : ℕ} (h : u ≤ v) : (2:ℝ)^u ≤ 2^v :=
  pow_le_pow_right₀ (by norm_num) h

lemma tolerance_le (H g : ℕ) {c : ℕ} (hc : c ≤ g) :
    tolerance H c (localError g H) ≤ 2^(2*g+H+4) := by
  unfold tolerance localError
  rw [← pow_add,show 2*g+H+4 = 2*g+H+3+1 by omega,pow_succ _ (2*g+H+3),mul_two]
  exact add_le_add (pow_mono (by omega)) (pow_mono (by omega))

lemma charge_le (H g : ℕ) (hd : d ≤ g) :
    charge d g H ≤ 2^(2*g+H+4) := by
  exact (add_le_add (pow_mono (show H ≤ H+1 by omega)) le_rfl).trans
    (tolerance_le H g hd)

lemma radius_le (H g : ℕ) (hd : d ≤ g) :
    Symbol.radiusCost d g H ≤ 2^(2*g+H+6) := by
  have h := charge_le H g hd
  have h₀ := pow_mono (show d+H ≤ 2*g+H+4 by omega)
  rw [Symbol.radiusCost,show 2*g+H+6=2*g+H+4+2 by omega,pow_add _ (2*g+H+4)]
  linarith only [h,h₀]

lemma error_le (hT : total J t b ≤ 2^H) (ha : A*t^b ≤ g) :
    error H A J t b g ≤ 2^(2*g+2*H+5) := by
  have hl := tolerance_le H g ha
  have ht : (total J t b:ℝ) ≤ 2^H := by exact_mod_cast hT
  unfold error
  dsimp only
  apply (mul_le_mul ht (add_le_add hl hl) (by unfold tolerance localError; positivity)
    (by positivity)).trans
  rw [← mul_two,← pow_succ,← pow_add]
  exact pow_mono (by omega)

theorem expense_bound (hd : d ≤ g) (hk : k ≤ g) (ha : A*t^b ≤ g)
    (hT : total J t b ≤ 2^H) (hU : Z.chosen.d ≤ 2^H) :
    let R := error H A J t b g
    let L := Symbol.radiusCost d g H + (R+R+R)
    L+L+Z.chosen.d*radius (g+(H+1)+1) k H ≤ 2^(expense H g) := by
  have ht : (Z.chosen.d:ℝ) ≤ 2^H := by exact_mod_cast hU
  have hc := (radius_le H g hd).trans (pow_mono (show 2*g+H+6 ≤ 2*g+3*H+7 by omega))
  have he := (error_le hT ha).trans (pow_mono (show 2*g+2*H+5 ≤ 2*g+3*H+7 by omega))
  have hu : Z.chosen.d*radius (g+(H+1)+1) k H ≤ 2^(2*g+3*H+7) := by
    apply (mul_le_mul_of_nonneg_right ht (by unfold radius; positivity)).trans
    rw [radius,← pow_add]
    exact pow_mono (by omega)
  dsimp only
  rw [show expense H g=2*g+3*H+7+5 by unfold expense;omega,pow_add _ (2*g+3*H+7)]
  linarith only [hc,he,hu,show 0 < (2:ℝ)^(2*g+3*H+7) by positivity]

#print axioms expense_bound
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
