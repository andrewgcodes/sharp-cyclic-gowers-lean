import OrdersPartnersLowerMask
import OrdersLowerTime
import SharpPartnersGrid

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset Balance Filter Topology
open Sharp.Obstruction (rounded)
open Sharp.Vertical (realZ)
open scoped Classical BigOperators
set_option autoImplicit false

variable {m r p : ℕ}

namespace Cutoff
open Counting Sharp.Obstruction.Clock

theorem expected_error [NeZero p] (hp : Nat.Prime p)
    {δ : ℝ} (hd : 0 < δ) (ht : δ ≤ 1/2) (hlarge : 1 ≤ δ*p) (u : Cycle (model m r) p) :
    (𝔼 x, ‖signal m r u x - output m r hd ((model m r).project (u.rep x))‖) ≤
      ((m*r:ℕ):ℝ) * (4 * δ) := by
  let bad := fun (i : Fin (m*r)) (x : ZMod p) => gap (time m r (u.rep x) i) < δ
  have he (i : Fin (m*r)) : Cube.pr (bad i) ≤ 4 * δ := by
    have hi : ∃ k : ℤ, (p:ℝ) * time m r (u.path 1) i = k := time_velocity u i
    simpa only [bad,time_rep,Pi.smul_apply,smul_eq_mul] using! grid hp hi hd ht hlarge
  have hb := Cube.pr_union_bound he
  rw [size,Fintype.card_fin,Gowers.pr_expect] at hb
  apply le_trans _ hb
  apply expect_le_expect
  intro x _
  rw [show signal m r u x = phase m r (u.rep x) from rfl,error hd]
  split
  · exact sub_le_self _ (mask_nonneg hd _)
  · rename_i h
    have hs : ∀ i, δ ≤ gap (time m r (u.rep x) i) :=
      fun i => le_of_not_gt fun hi => h ⟨i,hi⟩
    rw [mask_one hd hs,sub_self]

#print axioms expected_error
end Cutoff

/-- One continuous pure test works for all cycles of large prime
period, including cycles with some stationary time coordinates. -/
theorem pure_approx (m r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : (model m r).Readout) (P : ℕ), Pure m r F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ u : Cycle (model m r) p,
        (𝔼 x, ‖signal m r u x - F ((model m r).project (u.rep x))‖) ≤ ε := by
  let D : ℝ := (m*r:ℕ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  let δ := min (1/2) (ε / (4 * (D+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have ht : δ ≤ 1/2 := min_le_left _ _
  have hc : δ * (4 * (D+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨P,hP⟩ := exists_nat_gt (1 / δ)
  refine ⟨Cutoff.output m r hd,P,Cutoff.pure m r hd,Cutoff.output_unit m r hd,?_⟩
  intro p _ hp hlarge u
  have hw : 1 ≤ δ*p := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hP.le.trans (Nat.cast_le.mpr hlarge))
  apply (Cutoff.expected_error hp hd ht hw u).trans
  change D * (4 * δ) ≤ ε
  linarith

#print axioms pure_approx

end Cyclic.Orders.Nil.Lower
end
