import OrdersArityReport

/-! A single report criterion for the joint cyclic
conclusion. The observation need only approximate the
integrated pair on average. The graph used to obtain the
report is not prescribed in its conclusion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}
variable {p A B : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


def Reports (d : ℕ) : Prop :=
  ∃ A B : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ}
      {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p},
      unit f → Selected d n f E ξ → Report d (A*n) (B*n^(d+1)) (B*n) f

def PowerReports (d b : ℕ) : Prop :=
  ∃ A B n₀ : ℕ, ∀ t : ℕ, 2 ≤ t → n₀ ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      unit f → eps (t^b) ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) →
      Report d (A*t^b) (B*t^((d+1)*b)) (B*t^b) f

theorem Reports.selected (h : Reports d) : SelectedTest d := by
  obtain ⟨A,B,H⟩ := h
  refine ⟨A+B+1,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hp f E ξ hf he
  exact (hP hp hf he).readout hf (by omega)

theorem PowerReports.scaled (h : PowerReports d b) : Scaled d b := by
  obtain ⟨A,B,n₀,H⟩ := h
  refine ⟨A+B+1,n₀,by omega,fun t ht ht₀ => ?_⟩
  obtain ⟨P,hP⟩ := H t ht ht₀
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  have hr := hP hp hf hu
  rw [mul_comm (d+1) b,pow_mul] at hr
  exact hr.readout hf (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem combined_of_reports (step : ∀ j, 2 ≤ j → Lower j → Reports j)
    (s : ℕ) (hs : 4 ≤ s) : Goal.Combined s :=
  combined_of_selected (fun j hj prev => (step j hj prev).selected) s hs

theorem combined_of_power_reports
    (step : ∀ j, 2 ≤ j → Lower j → ∃ b, 3 ≤ b ∧ PowerReports j b)
    (s : ℕ) (hs : 4 ≤ s) : Goal.Combined s := by
  refine combined_of_powers ?_ s hs
  intro j hj prev
  obtain ⟨b,hb,h⟩ := step j hj prev
  exact ⟨b,hb,h.scaled⟩

#print axioms Reports.selected
#print axioms PowerReports.scaled
#print axioms combined_of_reports
#print axioms combined_of_power_reports

end Cyclic.Orders.Joint.Arity
end
