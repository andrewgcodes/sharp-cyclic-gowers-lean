import OrdersCrossingJoint

/-! At a fixed first step the spectrum of the
original signal in the second step is nonnegative. Its
total mass is at most one, so the signed correlation
controls the row energy. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


lemma row_expansion (u v : ZMod p → ℂ) :
    (𝔼 x, autocorr u x * conj (v x)) =
      ∑ j, ((‖hat u j‖^2:ℝ):ℂ)*conj (hat v j) := by
  simp only [autocorr_expansion,sum_mul,expect_sum_comm,hat,conj_expect,
    map_mul,starRingEnd_self_apply,mul_expect]
  refine sum_congr rfl fun j _ => expect_congr rfl fun x _ => ?_
  ring

lemma slice_energy (u v : ZMod p → ℂ) (hu : Bdd u) :
    ‖𝔼 x, autocorr u x * conj (v x)‖^2 ≤ ∑ j, ‖hat v j‖^2 * ‖hat u j‖^2 := by
  rw [row_expansion]
  have h := norm_sum_le (univ : Finset (ZMod p))
    (fun j => ((‖hat u j‖^2:ℝ):ℂ)*conj (hat v j))
  simp only [norm_mul,Complex.norm_real,Complex.norm_conj,Real.norm_of_nonneg (sq_nonneg _)] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (weighted_power (fun j => ‖hat u j‖^2) (fun j => ‖hat v j‖)
    (fun _ => sq_nonneg _) (spectrum_mass hu) (fun _ => norm_nonneg _)
    (by decide : 0 < 2)).trans_eq ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

def correlation := 𝔼 t, 𝔼 y, autocorr (clockDiff f t) y * conj (g t y)

theorem correlation_row (hf : Bdd f) : ‖correlation f g‖^2 ≤ rowEnergy f g := by
  unfold correlation rowEnergy
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K:=ℂ)) 2).trans ?_
  refine (expect_power (fun t => ‖𝔼 y, autocorr (clockDiff f t) y * conj (g t y)‖)
    (fun _ => norm_nonneg _) (by decide : 0 < 2)).trans ?_
  exact expect_le_expect fun t _ => slice_energy _ _ (Arity.clockDiff_bdd hf t)

theorem correlation_joint (hf : Bdd f) (hg : ∀ t, Bdd (g t)) :
    ‖correlation f g‖^16 ≤ jointEnergy f g := by
  rw [show (16:ℕ)=2*8 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (correlation_row f g hf) 8).trans
    (joint_bound f g hf hg)

#print axioms row_expansion
#print axioms slice_energy
#print axioms correlation_row
#print axioms correlation_joint

end Cyclic.Orders.Joint.Crossing
end
