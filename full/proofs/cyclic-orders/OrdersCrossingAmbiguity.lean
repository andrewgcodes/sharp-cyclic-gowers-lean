import OrdersCrossingTensor

/-! The magnitude of the auxiliary coefficient
is the squared Fourier mass of the genuine derivative at
the difference of the two phase-space points. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)


lemma phase_shift (t v : Plane p) (x : ZMod p) :
    conj (chi t.2 x) * chi v.2 x =
      chi (t.2-v.2) v.1 * conj (chi (t.2-v.2) (x+v.1)) := by
  simp only [chi,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma wave_gram (t v : Plane p) :
    gramEntry (waveRow f) t v =
      chi (t.2-v.2) v.1 * hat (clockDiff f (t.1-v.1)) (t.2-v.2) := by
  rw [gramEntry,hat,mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight v.1) _ _ fun x => ?_
  change waveRow f t x * conj (waveRow f v x) =
    chi (t.2-v.2) v.1 * (clockDiff f (t.1-v.1) (x+v.1) * conj (chi (t.2-v.2) (x+v.1)))
  simp only [waveRow,clockDiff,map_mul,starRingEnd_self_apply,
    show x+v.1+(t.1-v.1) = x+t.1 by abel]
  linear_combination f (x+t.1) * conj (f (x+v.1)) * phase_shift t v x

theorem auxiliary_norm (t v : Plane p) :
    ‖gramEntry (auxiliary f) t v‖ = ambiguity f (t-v) := by
  have h := congrArg (fun z : ℂ => ‖z‖) (plane_tensor f t v)
  simp only [norm_pow,norm_mul,pairing_norm,one_mul,wave_gram,norm_chi] at h
  exact h.symm

#print axioms phase_shift
#print axioms wave_gram
#print axioms auxiliary_norm

end Cyclic.Orders.Joint.Crossing
end
