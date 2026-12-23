import OrdersRadixTurnError

/-! Ten extra bits suffice for the chord errors at each
scale. The final real tolerance does not depend on the scale
count or on the magnitude of the original observations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n j l q : ℕ} {z : Seed P} {C : I → ℕ} {D R : I → Low p → Prop}
    {β : I → Low p → ZMod P} {W : I → Low p → ZMod P → ℂ}
    {A : I → Low p → ℂ} {b : X → I → Low p} {u : X → I → ZMod P}
variable {S r r' : ℝ} {x y : X} {m : ℕ}


lemma dyadic_slack (n : ℕ) :
    (2:ℝ)^n * (2*eps (n+10) + eps (n+10)) = 3/1024 := by
  unfold eps
  rw [pow_add]
  field_simp
  ring

theorem dyadic_turns (hS : 0 < S) (hm : S ≤ ((2:ℝ)^n)^m)
    (hx : |r| ≤ S/8) (hy : |r'| ≤ S/8)
    (f g : ℕ → ℂ)
    (hf : ∀ i ≤ m, ‖e (((2:ℝ)^n)^i*(r/S)) - f i‖ ≤ eps (n+10))
    (hg : ∀ i ≤ m, ‖e (((2:ℝ)^n)^i*(r'/S)) - g i‖ ≤ eps (n+10))
    (he : ∀ i ≤ m, ‖f i - g i‖ ≤ eps (n+10)) :
    |r-r'| < 1/(100*(2:ℝ)^n) := by
  have hs := (dyadic_slack n).trans_le (by norm_num : (3:ℝ)/1024 ≤ 1/4)
  refine (recover_noisy (by positivity) hs hS hm hx hy f g hf hg he).trans_lt ?_
  rw [lt_div_iff₀ (by positivity),mul_comm _ (100*(2:ℝ)^n),mul_assoc,dyadic_slack]
  norm_num

#print axioms dyadic_slack
#print axioms dyadic_turns

end Cyclic.Orders.Joint.Radix
end
