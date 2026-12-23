import OrdersRadixProbeChange

/-! The zero shift estimates the unknown coefficient.
Compare the two exact products first, then remove the
coefficient using just one lower bound on its magnitude. -/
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


lemma remove_factor {x y : ℂ} (hy : ‖y‖ = 1) (ha : γ ≤ ‖a‖)
    (h₀ : ‖a-b‖ ≤ ε) (h₁ : ‖a*x - b*y‖ ≤ δ) :
    γ * ‖x-y‖ ≤ δ + ε := by
  refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (b*y) _).trans (add_le_add h₁ ?_)
  rw [← sub_mul,norm_mul,hy,mul_one,norm_sub_rev]
  exact h₀

variable [NeZero P]

def Success (T : ℕ) (z : Seed P) (f : ZMod P → ℂ) (ξ : ZMod P) (a : ℂ)
    (u : ZMod P) (lam₀ : ℝ) : Prop :=
  ‖modulated T z f ξ 0 - a‖ ≤ lam₀ ∧
    ‖modulated T z f ξ u - a * chi ξ u‖ ≤ lam₀

def SamplesClose (T : ℕ) (z : Seed P) (f g : ZMod P → ℂ) (u u' : ZMod P) (ε : ℝ) :=
  (∀ i : Fin T, ‖f (site z i) - g (site z i)‖ ≤ ε) ∧
  ∀ i : Fin T, ‖f (site z i + u) - g (site z i + u')‖ ≤ ε

theorem compare_character [NeZero T] (hg : Bdd g) (h : PhaseClose δ z ξ ξ')
    (hs : SamplesClose T z f g u u' ε) (ha : γ ≤ ‖a‖)
    (hx : Success T z f ξ a u lam₀) (hy : Success T z g ξ' b u' lam₀) :
    γ * ‖chi ξ u - chi ξ' u'‖ ≤ 2*(2*lam₀ + ε + T*δ) := by
  have he : ∀ i : Fin T, ‖f (site z i + 0) - g (site z i + 0)‖ ≤ ε := by
    simpa only [add_zero] using hs.1
  have h₀ := compare_success hg h he hx.1 hy.1
  have h₁ := compare_success hg h hs.2 hx.2 hy.2
  exact (remove_factor (norm_chi _ _) ha h₀ h₁).trans_eq (by ring)

#print axioms remove_factor
#print axioms compare_character

end Cyclic.Orders.Joint.Radix
end
