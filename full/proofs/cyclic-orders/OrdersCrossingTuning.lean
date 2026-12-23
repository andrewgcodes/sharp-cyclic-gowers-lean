import OrdersCrossingEmpirical

/-! Separate the numerical requirements on the two lengths.
Only the second length depends on the list cardinality. -/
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


structure Tuning (p M T N B : ℕ) (α δ ε : ℝ) : Prop where
  target : 0 ≤ α
  cutoff : 0 ≤ δ
  tolerance : 0 < ε
  buffer : 2*δ + 2*ε ≤ α^2/2
  error : 8*ε ≤ δ^2
  amplification : separates M B δ
  short : T ≤ p
  long : N ≤ p
  filter_length : 2 ≤ (T:ℝ)*ε^2
  sample_length : 64*(M:ℝ) ≤ N*ε^2

def probeGain (δ : ℝ) := (1:ℝ)/2 * (δ^2/4)^2

def seedGain (T : ℕ) (δ : ℝ) := 1/(32*(T:ℝ))*probeGain δ

lemma probeGain_nonneg (δ : ℝ) : 0 ≤ probeGain δ := by
  unfold probeGain
  positivity

lemma seedGain_nonneg (T : ℕ) (δ : ℝ) : 0 ≤ seedGain T δ :=
  mul_nonneg (by positivity) (probeGain_nonneg δ)

theorem probe_gain [Nonempty I] [NeZero N] (h : Tuning p (Fintype.card I) T N B α δ ε)
    {U : I → ZMod p → ℂ} {V : ZMod p → ℂ} (hu : ∀ i, Bdd (U i)) (hv : Bdd V)
    {j : ZMod p} {k : I} (hk : α ≤ ‖hat (U k) j‖) (hj : isolated V j α ε) :
    probeGain δ ≤ 𝔼 z, ‖hat (fitted U V N B z) j‖^2 := by
  have hm := common_probe h.long h.tolerance h.sample_length (readings_bdd hu hv)
  have hd := mul_le_mul_of_nonneg_right hm (sq_nonneg (δ^2/4))
  rw [expect_mul] at hd
  refine hd.trans (expect_le_expect fun z _ => ?_)
  split
  next hz =>
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity)
      (fitted_frequency hu hv h.target h.cutoff h.tolerance.le h.buffer h.error
        h.amplification hk hj hz) 2
  rw [zero_mul]
  exact sq_nonneg _

#print axioms probeGain_nonneg
#print axioms seedGain_nonneg
#print axioms probe_gain

end Cyclic.Orders.Joint.Crossing
end
