import OrdersHaarPull
import SharpGowersTwistCube

/-!
# The first step of Haar induction

In step one the log chart is the identity. Each selected top mode
is invariant under the rational kernel of its character, which costs
at most one dimension, including for the constant character.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module Finset
open Sharp (Z eps)
open Sharp.Vertical (realSpace_le)
open scoped ComplexConjugate
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}

namespace FirstStep

lemma additive (hs : G.step = 1) (x y : Vec d) : G.mul x y = x+y := by
  funext i
  exact G.mul_low (G.level_one x) (G.level_one y) i (by have := G.degree i;omega)

lemma log_eq (hs : G.step = 1) (x : Vec d) : G.log x = x := by
  funext i
  have hi := (G.degree i).trans_eq hs
  simpa only [G.log_zero,Pi.zero_apply,sub_zero] using
    G.log_diff (x := x) (y := 0) (G.level_one x) i hi

lemma exp_eq (hs : G.step = 1) (x : Vec d) : G.exp x = x :=
  (log_eq hs (G.exp x)).symm.trans (G.log_exp x)

lemma ideal (hs : G.step = 1) (W : Submodule ℚ (VecQ d)) : G.ideal W := by
  intro x x' y y' hx hy
  simp only [Model.logMul,log_eq hs,exp_eq hs,additive hs,add_sub_add_comm]
  exact (realSpace W).add_mem hx hy

def label (χ : Z d) : VecQ d →ₗ[ℚ] ℚ :=
  Fintype.linearCombination ℚ (fun i => (χ i:ℚ))

lemma codim (χ : Z d) : finrank ℚ (VecQ d ⧸ (label χ).ker) ≤ 1 := by
  rw [(label χ).quotKerEquivRange.finrank_eq]
  exact (label χ).range.finrank_le.trans_eq (finrank_self ℚ)

lemma annihilator (χ : Z d) :
    realSpace (label χ).ker ≤ (Sharp.Vertical.pairing χ).ker := by
  apply realSpace_le
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have he : Sharp.Vertical.pairing χ (realQ x) = (label χ x : ℝ) := by
    change (∑ i, (χ i:ℝ) * (x i:ℝ)) = _
    simp only [label,Fintype.linearCombination_apply,smul_eq_mul,
      Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,hx,Rat.cast_zero]

lemma invariant (hs : G.step = 1) (F : G.Readout) (χ : Z d) :
    G.invariantBy (label χ).ker (G.topAction.mode F χ) := by
  intro x hx y
  rw [log_eq hs] at hx
  have hz : Sharp.Twist.dot χ x = 0 := annihilator χ hx
  have ht : G.level G.step x := by rw [hs];exact G.level_one _
  rw [G.top_mode_level F χ ht,Sharp.Twist.mFourier_dot,hz,Sharp.Twist.phase_zero,one_mul]

lemma self_bound {a : ℕ} (ha : 2 ≤ a) (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖G.meanCube a f‖ ≤ ‖G.pairing f f‖ := by
  have hu : Central.mass G f ≤ 1 := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun x =>
        pow_le_one₀ (norm_nonneg _) (hf x))).trans_eq ?_
    simp
  have he : ‖G.pairing f f‖ = Central.mass G f := by
    simp only [Model.pairing,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      integral_complex_ofReal,Complex.norm_real]
    exact Real.norm_of_nonneg (Central.mass_nn f)
  rw [he]
  exact (Central.mean_le ha f hf).trans (sq_le (Central.mass_nn f) hu)

end FirstStep

theorem haar_one_at (hn : 2 ≤ n) : HaarAt 1 n 1 (eps (3*n)) := by
  intro d G hs F hf h
  have hh : eps n ≤ ‖G.meanCube (G.step+1) F‖ := by rwa [hs]
  obtain ⟨χ,hχ⟩ := G.top_selection hs.ge F hf hn hh
  have hu := G.topAction.mode_bound F hf χ
  exact G.topAction.capture F χ ⟨_,FirstStep.ideal hs _,FirstStep.codim χ,_,hu,
    FirstStep.invariant hs F χ,hχ.trans (FirstStep.self_bound (by omega) _ hu)⟩

theorem haar_one : HaarBound 1 := by
  refine ⟨3,by decide,?_⟩
  intro n hn d G hs F hf h
  have ht : 0 < n := by omega
  exact (haar_one_at hn G hs F hf h).mono (show 0 < 3*n^3 by positivity) le_rfl

#print axioms haar_one_at
#print axioms haar_one
end Cyclic.Orders.Nil
