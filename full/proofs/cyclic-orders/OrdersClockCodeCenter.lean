import OrdersClockCodeMeasure

/-! Center each readout column once. The linear
combination of the new errors is bounded by the integer word
length, irrespective of the original real coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



open Corners (scalar)

lemma length {z : Fin r → ℤ} (hr : r ≤ n) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    cost z ≤ 2^(2*n) := by
  apply (sum_le_sum (s:=univ) (fun i _ => hz i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ (hr.trans Nat.lt_two_pow_self.le)

theorem center {v : ℝ} {c : Space W ⊥} {P : Fin r → Space W ⊥}
    {z : Fin r → ℤ} (hr : r ≤ n) (hz : ∀ i, (z i).natAbs ≤ 2^n)
    (h : Close (step W ⊥) (2^b) (real W ⊥ v - (c + eval P z))) :
    IBox (b+2*n+2) W (v - (scalar c + eval (scalar ∘ P) z)) := by
  have hc := Corners.residual c
  have he := Corners.word P (length hr hz)
  have hh := h.add (hc.add he)
  apply literal
  have hx : (2:ℝ)^b + (1 + 2^(2*n)) ≤ 2^(b+2*n+2) := by
    rw [pow_add (2:ℝ) (b+2*n) 2]
    have g (i : ℕ) (hi : i ≤ b+2*n) : (2:ℝ)^i ≤ 2^(b+2*n) :=
      pow_le_pow_right₀ (by norm_num) hi
    linarith only [g b (by omega),g (2*n) (by omega),g 0 (by omega)]
  convert hh.mono hx using 1
  rw [map_sub,map_add]
  abel

#print axioms center
end Cyclic.Orders.Joint.Digits
end
