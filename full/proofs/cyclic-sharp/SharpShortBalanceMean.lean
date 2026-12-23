import SharpShortEscapeDefs
import SharpCoordModeShift
import SharpShortApprox
import GowersOrthogonality

/-! Fourier tests on a periodic one-parameter orbit. Primality is
unnecessary for the vanishing of the sampled nontrivial characters. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Escape
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}

lemma phase_ne {t : ℝ} (h : ¬∃ z : ℤ, t = z) : Gowers.e t ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  rw [mul_comm _ (t:ℂ)] at hn
  have hp : 2*(Real.pi:ℂ)*Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hh := mul_right_cancel₀ hp hn
  exact h ⟨n,by exact_mod_cast hh⟩

variable [NeZero p]
def orbit (a : Vec d) (h : ZMod p) : Torus d := Ext.torus ((h.val:ℝ) • a)

theorem scalar_mean {r : ℝ} (hr : ∃ z : ℤ, (p:ℝ)*r = z) (hne : ¬∃ z : ℤ, r = z) :
    (𝔼 h : ZMod p, Gowers.e ((h.val:ℝ)*r)) = 0 := by
  obtain ⟨z,hz⟩ := hr
  let F := fun h : ZMod p => Gowers.e ((h.val:ℝ)*r)
  have he (h : ZMod p) : Gowers.e r * F h = F (h+1) := by
    have hd : (p:ℤ) ∣ (h.val:ℤ)+1-((h+1).val:ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp)
    obtain ⟨l,hl⟩ := hd
    have ht : (h.val:ℝ)+1-((h+1).val:ℝ) = (p:ℝ)*l := by exact_mod_cast hl
    have ht' : r + (h.val:ℝ)*r = ((h+1).val:ℝ)*r + ↑(z*l) := by
      rw [Int.cast_mul,← hz]
      linear_combination r * ht
    unfold F
    rw [← Twist.phase_add,ht',Gowers.e_int]
  have ht : Gowers.e r * (𝔼 h, F h) = 𝔼 h, F h := by
    rw [mul_expect]
    exact Fintype.expect_equiv (Equiv.addRight 1) _ _ he
  exact (mul_eq_zero.mp (show (Gowers.e r-1) * (𝔼 h, F h) = 0 by
    rw [sub_mul,one_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr (phase_ne hne))

lemma orbit_mean {a : Vec d} (ha : Coord.integral ((p:ℝ) • a))
    (k : Z d) (hne : ¬∃ z : ℤ, pairing k a = z) :
    (𝔼 h : ZMod p, mFourier k (orbit a h)) = 0 := by
  have hp := pairing_whole k ha
  rw [map_smul,smul_eq_mul] at hp
  simp only [orbit,mFourier_torus,map_smul,smul_eq_mul]
  exact scalar_mean hp hne

lemma orbit_trig (S : Finset (Z d)) (c : Poly d) {a : Vec d}
    (ha : Coord.integral ((p:ℝ) • a))
    (h : ∀ k ∈ S.erase 0, ¬∃ z : ℤ, pairing k a = z) :
    (𝔼 x : ZMod p, trig S c (orbit a x)) = ∫ y, trig S c y ∂haar d := by
  unfold trig
  rw [expect_sum_comm,integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [← mul_expect,integral_const_mul,torus_integral_char]
    by_cases hz : i = 0
    · simp [hz,mFourier_zero]
    · rw [if_neg hz,orbit_mean ha i (h i (mem_erase.mpr ⟨hz,hi⟩))]
  · exact fun i _ => (continuous_const.mul (mFourier i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [NeZero p] in
theorem orbit_distribution (f : Torus d → ℂ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (Z d), (∀ k ∈ S, k ≠ 0) ∧ ∀ (p : ℕ) [NeZero p] (a : Vec d),
      Coord.integral ((p:ℝ) • a) → (∀ k ∈ S, ¬∃ z : ℤ, pairing k a = z) →
        ‖(𝔼 x : ZMod p, f (orbit a x)) - ∫ y, f y ∂haar d‖ ≤ ε := by
  obtain ⟨S,c,hc⟩ := trig_dense f hf (half_pos hε)
  refine ⟨S.erase 0,fun _ hk => (mem_erase.mp hk).1,?_⟩
  intro p _ a ha hh
  have hm := orbit_trig S c ha hh
  have hi := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    (μ := haar d)
  have hj := (trig_continuous S c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := haar d)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 x : ZMod p, trig S c (orbit a x)) _).trans ?_
  rw [← expect_sub_distrib,hm, norm_sub_rev (∫ y, trig S c y ∂haar d),← integral_sub hi hj]
  refine (add_le_add ((RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty fun _ _ => hc _)) ?_).trans_eq (add_halves ε)
  exact (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall hc)).trans_eq (by simp)

#print axioms scalar_mean
#print axioms orbit_distribution
end Cyclic.Sharp.Balance.Escape
end
