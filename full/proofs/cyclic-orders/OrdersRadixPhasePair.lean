import OrdersRadixPhaseBins

/-! Use the same two labels at the intercept and the
increment for every shift. The label count is independent
of the number of sample sites and requested shifts. -/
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
open NearFour.Phase (bin bin_lt bin_mem)
variable {m : ℕ}


abbrev Labels (m : ℕ) := Arc m × Arc m

theorem label_count (m : ℕ) : Fintype.card (Labels m) = 2^(2*(m+3)) := by
  simp only [Labels,Arc,Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]

variable [NeZero P]

def phaseLabel (m : ℕ) (ξ x : ZMod P) : Arc m :=
  arc m ((ξ.val:ℝ)*x.val/P)

def labels (m : ℕ) (z : Seed P) (ξ : ZMod P) : Labels m :=
  (phaseLabel m ξ z.1,phaseLabel m ξ z.2)

lemma phaseLabel_close {x : ZMod P} (he : phaseLabel m ξ x = phaseLabel m ξ' x) :
    ‖chi ξ x - chi ξ' x‖ ≤ eps m := by
  rw [chi_val,chi_val]
  exact arc_close he

theorem labels_close (he : labels m z ξ = labels m z ξ') : PhaseClose (eps m) z ξ ξ' :=
  ⟨phaseLabel_close (congrArg Prod.fst he),phaseLabel_close (congrArg Prod.snd he)⟩

#print axioms label_count
#print axioms phaseLabel_close
#print axioms labels_close

end Cyclic.Orders.Joint.Radix
end
