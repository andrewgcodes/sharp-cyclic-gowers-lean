import OrdersCrossingTuning

/-! The uniform filter and sample parameters are drawn
independently of the test frequency. The list and input row
are fixed before either draw. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}


abbrev Trial (p : ℕ) := ZMod p × ZMod p × Seed p

def trialRow (U : I → ZMod p → ℂ) (V : ZMod p → ℂ)
    (T N B : ℕ) (a : Trial p) :=
  fitted U (isolate V T a.1 a.2.1) N B a.2.2

theorem trial_row_bdd [Nonempty I] [NeZero T] [NeZero N] {U : I → ZMod p → ℂ}
    {V : ZMod p → ℂ} (hu : ∀ i, Bdd (U i)) (hv : Bdd V) (a : Trial p) :
    Bdd (trialRow U V T N B a) :=
  combine_bdd hu (aligned_budget B
    (scores_bdd (T:=N) hu (isolate_bdd V (T:=T) hv a.1 a.2.1) a.2.2))

theorem trial_gain [Nonempty I] [NeZero T] [NeZero N]
    (h : Tuning p (Fintype.card I) T N B α δ ε)
    {U : I → ZMod p → ℂ} {V : ZMod p → ℂ} (hu : ∀ i, Bdd (U i)) (hv : Bdd V)
    {j : ZMod p} {k : I} (hk : α ≤ ‖hat (U k) j‖) (hj : α ≤ ‖hat V j‖) :
    seedGain T δ ≤ 𝔼 a : Trial p, ‖hat (trialRow U V T N B a) j‖^2 := by
  have hm := isolation_mass V hv h.short h.tolerance h.filter_length hj
  have hd := mul_le_mul_of_nonneg_right hm (probeGain_nonneg δ)
  rw [expect_mul] at hd
  rw [← univ_product_univ,expect_product]
  refine hd.trans (expect_le_expect fun r _ => ?_)
  rw [expect_mul,← univ_product_univ,expect_product]
  refine expect_le_expect fun n _ => ?_
  split
  next hi =>
    rw [one_mul]
    exact probe_gain h hu (isolate_bdd V hv r n) hk hi
  rw [zero_mul]
  exact expect_nonneg fun _ _ => sq_nonneg _

#print axioms trial_row_bdd
#print axioms trial_gain

end Cyclic.Orders.Joint.Crossing
end
