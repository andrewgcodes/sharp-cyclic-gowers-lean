import SharpPartnersMask
import SharpPartnersGrid

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {r p : ℕ}

namespace Clock
open Counting Finset

theorem expected_error [NeZero p] (hp : Nat.Prime p)
    {δ : ℝ} (hd : 0 < δ) (ht : δ ≤ 1/2) (hlarge : 1 ≤ δ*p) (u : Cycle (model r) p) :
    (𝔼 x, ‖signal r u x - output r hd ((model r).project (u.rep x))‖) ≤ r * (4 * δ) := by
  let bad := fun (i : Fin r) (x : ZMod p) => gap (time r (u.rep x) i) < δ
  have he (i : Fin r) : Cube.pr (bad i) ≤ 4 * δ := by
    have hi : ∃ k : ℤ, (p:ℝ) * time r (u.path 1) i = k := time_integral u i
    simpa only [bad,time_rep,Pi.smul_apply,smul_eq_mul] using! grid hp hi hd ht hlarge
  have hb := Cube.pr_union_bound he
  rw [size,Fintype.card_fin,Gowers.pr_expect] at hb
  apply le_trans _ hb
  apply expect_le_expect
  intro x _
  rw [show signal r u x = phase r (u.rep x) from rfl,error hd]
  split
  · exact sub_le_self _ (mask_nonneg hd _)
  · rename_i h
    have hs : ∀ i, δ ≤ gap (time r (u.rep x) i) :=
      fun i => le_of_not_gt fun hi => h ⟨i,hi⟩
    rw [mask_one hd hs,sub_self]

#print axioms expected_error
end Clock

/-- A single continuous pure test approximates the signal on every
cycle of sufficiently large prime period. The cutoff and the period
threshold depend only on the dimension and the requested error. -/
theorem pure_approx (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Regular.Readout (model r)) (P : ℕ), Pure r F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ u : Cycle (model r) p,
        (𝔼 x, ‖signal r u x - F ((model r).project (u.rep x))‖) ≤ ε := by
  let δ := min (1/2) (ε / (4 * (r+1:ℝ)))
  have hd : 0 < δ := by unfold δ; positivity
  have ht : δ ≤ 1/2 := min_le_left _ _
  have hc : δ * (4 * (r+1:ℝ)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨P,hP⟩ := exists_nat_gt (1 / δ)
  refine ⟨Clock.output r hd,P,Clock.pure r hd,Clock.output_unit r hd,?_⟩
  intro p _ hp hlarge u
  have hw : 1 ≤ δ*p := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hP.le.trans (Nat.cast_le.mpr hlarge))
  apply (Clock.expected_error hp hd ht hw u).trans
  linarith

#print axioms pure_approx

end Cyclic.Sharp.Obstruction
end
