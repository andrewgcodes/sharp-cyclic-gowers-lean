import OrdersRadixProbeLaw

/-! The same random progression supplies all tests on
one event of large mass. Its length is fixed before the
observed sites or their joint law are selected. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}


theorem common_progression [Fact (Nat.Prime P)] [NeZero T] (μ : Law X)
    (ht : T ≤ P) (hε : 0 < ε) (hs : 32*(Fintype.card I:ℝ) ≤ T*(δ*ε^2))
    {F : X → I → ZMod P → ℂ} (hf : ∀ x, 0 < μ.mass x → ∀ i, Bdd (F x i)) :
    ∃ z : Seed P, 1-δ ≤ μ.probability (fun x => accurate (F x) T ε z) :=
  freeze_law μ (fun x => accurate (F x) T ε)
    (fun x hx => accurate_mass ht hε hs (hf x hx))

theorem common_targets [Fact (Nat.Prime P)] [NeZero T] (μ : Law X)
    (ht : T ≤ P) (hε : 0 < ε) (hs : 32*(Fintype.card I:ℝ) ≤ T*(δ*ε^2))
    {F : X → I → ZMod P → ℂ} (hf : ∀ x, 0 < μ.mass x → ∀ i, Bdd (F x i))
    {A : X → I → ℂ} (ha : ∀ x, 0 < μ.mass x → ∀ i, (𝔼 v, F x i v) = A x i) :
    ∃ z : Seed P, 1-δ ≤ μ.probability (fun x =>
      ∀ i, ‖probe T z (F x i) - A x i‖ ≤ ε) := by
  obtain ⟨z,hz⟩ := common_progression μ ht hε hs hf
  refine ⟨z,hz.trans ?_⟩
  apply μ.avg_mono
  intro x hx
  by_cases he : ∀ i, ‖probe T z (F x i) - A x i‖ ≤ ε
  · have hb : accurate (F x) T ε z := fun i => by rw [ha x hx]; exact he i
    rw [if_pos hb,if_pos he]
  have hb : ¬ accurate (F x) T ε z := fun h => he fun i => by rw [← ha x hx]; exact h i
  rw [if_neg hb,if_neg he]

#print axioms common_progression
#print axioms common_targets

end Cyclic.Orders.Joint.Radix
end
