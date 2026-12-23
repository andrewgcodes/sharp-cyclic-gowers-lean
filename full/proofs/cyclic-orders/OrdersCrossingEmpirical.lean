import OrdersCrossingMixture

/-! For an isolated target and accurate scores the same
frequency survives in the bounded mixture. Its coefficients
depend only on the sampled values. -/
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


def readings (U : I → ZMod p → ℂ) (V : ZMod p → ℂ) (i : I) (y : ZMod p) :=
  U i y * conj (V y)

def scores (U : I → ZMod p → ℂ) (V : ZMod p → ℂ) (T : ℕ) (z : Seed p) (i : I) :=
  probe T z (readings U V i)

def fitted (U : I → ZMod p → ℂ) (V : ZMod p → ℂ) (T B : ℕ) (z : Seed p) :=
  combine U (aligned B (scores U V T z))

omit [Fintype I] [Fact (Nat.Prime p)] in
lemma readings_bdd {U : I → ZMod p → ℂ} {V : ZMod p → ℂ} (hu : ∀ i, Bdd (U i))
    (hv : Bdd V) (i : I) : Bdd (readings U V i) := by
  intro y
  rw [readings,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hu i y) (norm_nonneg _) (hv y)

omit [Fintype I] [Fact (Nat.Prime p)] in
lemma scores_bdd [NeZero T] {U : I → ZMod p → ℂ} {V : ZMod p → ℂ} (hu : ∀ i, Bdd (U i))
    (hv : Bdd V) (z : Seed p) : Bdd (scores U V T z) :=
  fun i => probe_norm z (readings_bdd hu hv i)

theorem fitted_frequency [Nonempty I] [NeZero T] {U : I → ZMod p → ℂ} {V : ZMod p → ℂ}
    (hu : ∀ i, Bdd (U i)) (hv : Bdd V) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hc : 2*δ + 2*ε ≤ α^2/2) (hs : 8*ε ≤ δ^2)
    (hb : separates (Fintype.card I) B δ) {j : ZMod p} {k : I}
    (hk : α ≤ ‖hat (U k) j‖) (hj : isolated V j α ε)
    {z : Seed p} (hz : accurate (readings U V) T ε z) :
    δ^2/4 ≤ ‖hat (fitted U V T B z) j‖ := by
  have he (i : I) : ‖scores U V T z i - response (U i) V‖ ≤ ε := hz i
  have hm : 2*δ ≤ ‖scores U V T z k‖ := by
    have hr := norm_sub_norm_le (response (U k) V) (scores U V T z k)
    rw [norm_sub_rev] at hr
    linarith only [hc,hr,he k,response_lower (hu k) hα hε hk hj]
  have hq := scores_bdd (T:=T) hu hv z
  have hd := combine_gain hq hδ hε hb hm he
  have hn := frequency_lower (combine_bdd hu (aligned_budget B hq)) hv hε hj.2
  unfold fitted
  linarith only [hd,hn,hs]

#print axioms readings_bdd
#print axioms scores_bdd
#print axioms fitted_frequency

end Cyclic.Orders.Joint.Crossing
end
