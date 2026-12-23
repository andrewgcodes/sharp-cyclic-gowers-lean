import OrdersRadixJointProbes
import OrdersCrossingPowerContinuity

/-! The intercept and the increment determine every
modulating character on an affine progression. Two endpoint
errors accumulate at most linearly in its length. -/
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


variable [NeZero P]

def PhaseClose (δ : ℝ) (z : Seed P) (ξ ξ' : ZMod P) :=
  ‖chi ξ z.1 - chi ξ' z.1‖ ≤ δ ∧ ‖chi ξ z.2 - chi ξ' z.2‖ ≤ δ

lemma site_character (ξ : ZMod P) (z : Seed P) (i : Fin T) :
    chi ξ (site z i) = chi ξ z.1 * chi ξ z.2 ^ i.val := by
  have he (j : ℕ) : chi ξ (j • z.2) = chi ξ z.2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul,chi_add,ih,pow_succ]
  rw [site,chi_add,← nsmul_eq_mul,he]

theorem PhaseClose.at_site (h : PhaseClose δ z ξ ξ') (i : Fin T) :
    ‖chi ξ (site z i) - chi ξ' (site z i)‖ ≤ T*δ := by
  have hδ := (norm_nonneg _).trans h.1
  have hh := Crossing.disk_power (norm_chi _ _).le (norm_chi _ _).le h.2 i.val
  rw [site_character,site_character]
  have hp : ‖chi ξ z.2 ^ i.val‖ ≤ 1 := by rw [norm_pow,norm_chi,one_pow]
  refine (Crossing.product_change hp hh).trans ?_
  rw [norm_chi,one_mul]
  have hi : (i.val:ℝ)+1 ≤ T := by exact_mod_cast i.isLt
  have he := mul_le_mul_of_nonneg_right hi hδ
  rw [add_mul,one_mul] at he
  exact (add_le_add h.1 le_rfl).trans (by rw [add_comm]; exact he)

#print axioms site_character
#print axioms PhaseClose.at_site

end Cyclic.Orders.Joint.Radix
end
