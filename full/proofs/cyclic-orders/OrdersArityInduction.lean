import OrdersArityStep

/-! Use strong induction so that a new arity may
use the prime conclusions and the real criteria at every
strictly smaller arity. The upper test at the current
arity is the only new input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


def Lower (d : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j < d → Signal j ∧ Prime (j+2)

theorem prime_from_lower (hd : 2 ≤ d) (h : Lower d) : Prime (d+1) := by
  rcases hd.eq_or_lt with he | he
  · subst d
    exact prime_four
  have hj := (h (d-1) (by omega) (by omega)).2
  rwa [show d-1+2 = d+1 by omega] at hj

theorem inductive_step (step : ∀ j, 2 ≤ j → Lower j → Signal j)
    (d : ℕ) (hd : 2 ≤ d) : Signal d ∧ Prime (d+2) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have prev : Lower d := fun j hj hlt => ih j hlt hj
    have hs := step d hd prev
    exact ⟨hs,hs.prime (prime_from_lower hd prev)⟩

theorem combined (step : ∀ j, 2 ≤ j → Lower j → Signal j)
    (s : ℕ) (hs : 4 ≤ s) : Goal.Combined s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    exact combined_four
  obtain ⟨d,rfl⟩ : ∃ d, s = d+3 := ⟨s-3,by omega⟩
  exact ((inductive_step step d (by omega)).2.dyadic (by omega)).combined

theorem combined_of_selected (step : ∀ j, 2 ≤ j → Lower j → SelectedTest j)
    (s : ℕ) (hs : 4 ≤ s) : Goal.Combined s :=
  combined (fun j hj prev => (step j hj prev).signal) s hs

theorem combined_of_powers (step : ∀ j, 2 ≤ j → Lower j → ∃ b, 3 ≤ b ∧ Scaled j b)
    (s : ℕ) (hs : 4 ≤ s) : Goal.Combined s := by
  refine combined ?_ s hs
  intro j hj prev
  obtain ⟨b,hb,ht⟩ := step j hj prev
  exact ht.signal hb

#print axioms prime_from_lower
#print axioms inductive_step
#print axioms combined
#print axioms combined_of_selected
#print axioms combined_of_powers

end Cyclic.Orders.Joint.Arity
end
