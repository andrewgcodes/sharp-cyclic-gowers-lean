import OrdersRadixPairCoefficient

/-! Retain a large Fourier coefficient on a subset of the
actual supported pairs. This bound is for the ambient density,
so it does not incur a second factor for the support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
variable {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}
variable {η : ℝ}


variable [NeZero p] [NeZero P]

def hit (D : Low p → Prop) (β : Low p → ZMod P) (Q : ZMod (P*p^2) → ℂ)
    (η : ℝ) (z : Low p) := D z ∧ η ≤ ‖response Q β z‖

theorem response_mass (hQ : Bdd Q) (hη : 0 ≤ η)
    (hc : η ≤ ‖𝔼 x, test D β x * conj (Q x)‖) :
    η/2 ≤ pr (hit D β Q (η/2)) := by
  rw [test_pairing] at hc
  have he (z : Low p) : ‖if D z then conj (response Q β z) else 0‖ ≤
      (if hit D β Q (η/2) z then (1:ℝ) else 0) + η/2 := by
    by_cases hz : D z
    · rw [if_pos hz,Complex.norm_conj]
      split
      · exact (response_bound hQ β z).trans (le_add_of_nonneg_right (by positivity))
      next hn =>
        rw [zero_add]
        exact le_of_not_ge (fun h => hn ⟨hz,h⟩)
    simp only [norm_zero,hit,hz,false_and,if_false,zero_add]
    positivity
  have ht := hc.trans ((RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect fun z _ => he z))
  rw [expect_add_distrib,Fintype.expect_const] at ht
  rw [Gowers.pr_expect]
  linarith

theorem response_dyadic (hQ : Bdd Q) {a : ℕ}
    (hc : eps a ≤ ‖𝔼 x, test D β x * conj (Q x)‖) :
    eps (a+1) ≤ pr (hit D β Q (eps (a+1))) := by
  rw [Sharp.Select.eps_half]
  exact response_mass hQ (Sharp.Select.eps_pos a).le hc

#print axioms response_mass
#print axioms response_dyadic

end Cyclic.Orders.Joint.Radix
end
