import OrdersCrossingWitness
import OrdersLayersNearFourVariance

/-! Take complex scores on a single random progression.
The real and imaginary variances are both controlled by
the established pairwise independence calculation. -/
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


def probe (T : ℕ) (z : Seed p) (F : ZMod p → ℂ) :=
  𝔼 a : Fin T, F (site z a)

omit [Fact (Nat.Prime p)] in
lemma probe_norm [NeZero T] (z : Seed p) {F : ZMod p → ℂ} (hf : Bdd F) :
    ‖probe T z F‖ ≤ 1 := by
  unfold probe
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun _ _ => hf _)

lemma imaginary_mean {J : Type} [Fintype J] (F : J → ℂ) :
    (𝔼 a, F a).im = 𝔼 a, (F a).im := by
  have he (z : ℂ) : z.im = (z * (-Complex.I)).re := by simp [Complex.mul_re]
  rw [he,expect_mul,Complex.re_expect]
  exact expect_congr rfl fun _ _ => (he _).symm

theorem probe_mse [NeZero T] (ht : T ≤ p) {F : ZMod p → ℂ} (hf : Bdd F) :
    (𝔼 z : Seed p, ‖probe T z F - 𝔼 x, F x‖^2) ≤ 32/(T:ℝ) := by
  have hr := variance (f:=fun x => (F x).re) ht (fun x =>
    (Complex.abs_re_le_norm _).trans ((hf x).trans (by norm_num)))
  have hi := variance (f:=fun x => (F x).im) ht (fun x =>
    (Complex.abs_im_le_norm _).trans ((hf x).trans (by norm_num)))
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    probe,Complex.re_expect,imaginary_mean,← sq,expect_add_distrib]
  exact (add_le_add hr hi).trans_eq (by ring)

#print axioms probe_norm
#print axioms imaginary_mean
#print axioms probe_mse

end Cyclic.Orders.Joint.Crossing
end
