import OrdersRadixProbeRatio

/-! Use one condition on the sampling error, input error
and phase error for arbitrary shifts. The tolerance scales
linearly with the retained coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n K : ℕ} {D R : Low p → Prop} {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ}
  {A : Low p → ℂ}
variable {lam₀ γ : ℝ} {z : Seed P} {ξ ξ' u u' : ZMod P}
variable {a b : ℂ} {f g : ZMod P → ℂ}


variable [NeZero P]

theorem character_accuracy [NeZero T] (hg : Bdd g) (h : PhaseClose δ z ξ ξ')
    (hs : SamplesClose T z f g u u' ε) (hγ : 0 < γ) (ha : γ ≤ ‖a‖)
    (hx : Success T z f ξ a u lam₀) (hy : Success T z g ξ' b u' lam₀)
    {τ : ℝ} (hτ : 8*lam₀ ≤ γ*τ) (he : ε ≤ lam₀) (hd : T*δ ≤ lam₀) :
    ‖chi ξ u - chi ξ' u'‖ ≤ τ := by
  refine le_of_mul_le_mul_left ((compare_character hg h hs ha hx hy).trans ?_) hγ
  linarith only [hτ,he,hd]

theorem measured_success {b : Low p} (h₀ :
    ‖probe T z (testAt W β b 0) - targetAt A β b 0‖ ≤ lam₀)
    (hu : ‖probe T z (testAt W β b u) - targetAt A β b u‖ ≤ lam₀) :
    Success T z (W b) (β b) (A b) u lam₀ := by
  rw [targetAt,chi_zero,mul_one] at h₀
  exact ⟨h₀,hu⟩

#print axioms character_accuracy
#print axioms measured_success

end Cyclic.Orders.Joint.Radix
end
