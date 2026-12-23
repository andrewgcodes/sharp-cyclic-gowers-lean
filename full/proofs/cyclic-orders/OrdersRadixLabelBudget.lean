import OrdersRadixProbeBudget

/-! A lower bound on one measured coefficient and the
requested chord error determine the extra bits. The label
count contains no factor for the number of samples. -/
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
variable {l q j : ℕ} {a b : ℂ} {f g : ZMod P → ℂ}


def tolerance (l q : ℕ) := l+q+3

def bits (j l q : ℕ) := cost j (tolerance l q) + tolerance l q

lemma coefficient_cost (l q : ℕ) : 8*eps (tolerance l q) = eps l*eps q := by
  rw [Sharp.Select.eps_mul,tolerance,eps,eps,pow_add (2:ℝ) (l+q) 3]
  field_simp
  ring

theorem coded_accuracy [NeZero P] (hg : Bdd g)
    (h : labels (bits j l q) z ξ = labels (bits j l q) z ξ')
    (hs : SamplesClose (length j (tolerance l q)) z f g u u' (eps (tolerance l q)))
    (ha : eps l ≤ ‖a‖)
    (hx : Success (length j (tolerance l q)) z f ξ a u (eps (tolerance l q)))
    (hy : Success (length j (tolerance l q)) z g ξ' b u' (eps (tolerance l q))) :
    ‖chi ξ u - chi ξ' u'‖ ≤ eps q := by
  let _ : NeZero (length j (tolerance l q)) := ⟨(length_pos _ _).ne'⟩
  exact character_accuracy hg (labels_close h) hs (Sharp.Select.eps_pos _) ha hx hy
    (coefficient_cost l q).le le_rfl (length_error _ _).le

theorem bits_count (j l q : ℕ) :
    Fintype.card (Labels (bits j l q)) = 2^(2*j+6*l+6*q+48) := by
  rw [label_count,bits,cost,tolerance]
  congr 1
  omega

#print axioms coefficient_cost
#print axioms coded_accuracy
#print axioms bits_count

end Cyclic.Orders.Joint.Radix
end
