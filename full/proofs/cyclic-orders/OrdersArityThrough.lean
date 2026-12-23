import OrdersThreeCombined
import OrdersArityCriterion

/-! An order s needs new tests only through s.
Every smaller arity is available at the inductive step and
the first three norm orders have no extra hypotheses. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


def Through (s : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → Signal j

theorem Through.step {s : ℕ} (h : Through s) (d : ℕ) (hd : 2 ≤ d) (hs : d+3 ≤ s) :
    Signal d ∧ Prime (d+2) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have prev : Lower d := fun j hj hlt => ih j hlt hj (by omega)
    have ht := h d hd hs prev
    exact ⟨ht,ht.prime (prime_from_lower hd prev)⟩

theorem Through.combined {s : ℕ} (h : Through s) (hs : 2 ≤ s) : Goal.Combined s := by
  by_cases h2 : s = 2
  · subst s
    exact Goal.combined_two
  by_cases h3 : s = 3
  · subst s
    exact Three.combined_three
  by_cases h4 : s = 4
  · subst s
    exact combined_four
  obtain ⟨d,rfl⟩ : ∃ d, s = d+3 := ⟨s-3,by omega⟩
  exact ((h.step d (by omega) le_rfl).2.dyadic (by omega)).combined

theorem small_orders (s : ℕ) (hs : 2 ≤ s) (hu : s ≤ 4) : Goal.Combined s := by
  refine Through.combined ?_ hs
  intro j hj hle
  omega

theorem through_reports {s : ℕ}
    (h : ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → ∃ b, 3 ≤ b ∧ PowerReports j b) : Through s := by
  intro j hj hle prev
  obtain ⟨b,hb,hr⟩ := h j hj hle prev
  exact hr.scaled.signal hb

#print axioms Through.step
#print axioms Through.combined
#print axioms small_orders
#print axioms through_reports

end Cyclic.Orders.Joint.Arity
end
