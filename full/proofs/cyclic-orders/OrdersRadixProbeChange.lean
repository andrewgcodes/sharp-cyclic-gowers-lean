import OrdersRadixProbePhase

/-! Compare two observed scores using only the two
phase estimates and the values at the requested sample
sites. The high translations may be different. -/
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

def modulated (T : ℕ) (z : Seed P) (f : ZMod P → ℂ) (ξ u : ZMod P) :=
  probe T z (fun v => f (v+u) * conj (chi ξ v))

theorem compare_probe [NeZero T] {f g : ZMod P → ℂ} (hg : Bdd g)
    (h : PhaseClose δ z ξ ξ') (hs : ∀ i : Fin T, ‖f (site z i + u) - g (site z i + u')‖ ≤ ε) :
    ‖modulated T z f ξ u - modulated T z g ξ' u'‖ ≤ ε + T*δ := by
  unfold modulated probe
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro i _
  exact Crossing.paired_change (norm_chi _ _).le (hg _) (hs i) (h.at_site i)

theorem compare_success [NeZero T] {f g : ZMod P → ℂ} {a b : ℂ} (hg : Bdd g)
    (h : PhaseClose δ z ξ ξ') (hs : ∀ i : Fin T, ‖f (site z i + u) - g (site z i + u')‖ ≤ ε)
    (ha : ‖modulated T z f ξ u - a‖ ≤ lam₀) (hb : ‖modulated T z g ξ' u' - b‖ ≤ lam₀) :
    ‖a-b‖ ≤ lam₀ + (ε + T*δ) + lam₀ := by
  rw [norm_sub_rev] at ha
  exact (norm_sub_le_norm_sub_add_norm_sub a (modulated T z g ξ' u') b).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a (modulated T z f ξ u) _).trans
      (add_le_add ha (compare_probe hg h hs))) hb)

#print axioms compare_probe
#print axioms compare_success

end Cyclic.Orders.Joint.Radix
end
