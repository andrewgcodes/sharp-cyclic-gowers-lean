import SharpLinkApprox
import SharpLinkFinite
import SharpShortStability
import ControlPeriodTransfer

/-! Passage to essentially bounded Haar-measurable functions. -/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset
set_option autoImplicit false
variable {k j d n : ℕ}

def HaarRank (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
      (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU k f →
      ∃ W : Finset (Z d), (rank W : ℝ) ≤ C * (Real.logb 2 (2/δ))^j ∧
        (δ/2)^C ≤ mass (mFourierCoeff f) W

namespace Assembly

lemma power_haar (k : ℕ) (f : Torus d → ℂ) :
    torusU k f ^ (2^k) = ‖torusAvg k f‖ := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,torusU] using
    Real.rpow_inv_natCast_pow (norm_nonneg (torusAvg k f)) (show (2:ℕ)^k ≠ 0 by positivity)

lemma preserve_power (k n : ℕ) {f g : Torus d → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf' : ∀ x, ‖f x‖ ≤ 1)
    (hg' : ∀ x, ‖g x‖ ≤ 1) (hu : eps n ≤ torusU k f)
    (he : (∫ x, ‖f x - g x‖ ∂haar d) ≤ (eps n)^(2^k) / (2 * (2:ℝ)^k)) :
    eps (n+1) ≤ torusU k g := by
  have hp : 0 < eps n := by unfold eps; positivity
  have h := (torusAvg_dist k f g hf hg hf' hg').trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have h' : (2:ℝ)^k * (eps n ^ (2^k) / (2*2^k)) = eps n ^ (2^k) / 2 := by field_simp
  rw [h'] at h
  have hl := (pow_le_pow_left₀ hp.le hu ((2:ℕ)^k)).trans_eq (power_haar k _)
  apply (pow_le_pow_iff_left₀ (by unfold eps; positivity)
    (by unfold torusU; positivity) (by positivity : (2:ℕ)^k ≠ 0)).mp
  rw [power_haar,show eps (n+1) = eps n / 2 by rw [eps,eps,pow_succ,div_div],div_pow]
  apply le_trans (div_le_div_of_nonneg_left (pow_nonneg hp.le _) (by norm_num)
    (show (2:ℝ) ≤ 2^(2^k:ℕ) from le_self_pow₀ (by norm_num) (by positivity)))
  linarith only [h,hl,norm_sub_norm_le (torusAvg k f) (torusAvg k g)]

lemma measurable_aux (h : ContinuousRank k j) :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {d : ℕ} (f : Torus d → ℂ),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ torusU k f →
      ∃ W : Finset (Z d), rank W ≤ C*(n+1)^j ∧
        eps (C*(n+1)+2) ≤ mass (mFourierCoeff f) W := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro n hn d f hf hb hu
  let η := min (eps n ^ (2^k) / (2*(2:ℝ)^k)) (eps (C*(n+1)) / 8)
  have hη : 0 < η := by unfold η eps; positivity
  obtain ⟨g,hg,hg',he,hm⟩ := bounded_approx hf hb hη
  have hgU := preserve_power k n hf hg.measurable hb hg' hu (he.trans (min_le_left _ _))
  obtain ⟨W,hr,ht⟩ := hC (n+1) (by omega) g hg hg' hgU
  refine ⟨W,hr,?_⟩
  have hη' : η ≤ eps (C*(n+1)) / 8 := min_le_right _ _
  rw [show eps (C*(n+1)+2) = eps (C*(n+1)) / 4 by rw [eps,eps,pow_add,div_div];norm_num]
  linarith only [hη',ht,hm W]

theorem haar_rank (h : ContinuousRank k j) : HaarRank k j := by
  obtain ⟨C,hC⟩ := measurable_aux h
  let b := C*24^j + 12*(2*C+1)
  refine ⟨b,by unfold b;omega,?_⟩
  intro d δ hδ hu f hm hb hf
  obtain ⟨g,hg,hg',he⟩ := representative hm hb
  obtain ⟨hq,he'⟩ := ae_same he k
  rw [hq] at hf
  rw [he']
  obtain ⟨h1,n,hn,hn',hs,ht⟩ := Control.Period.choose_scale hδ hu
  have hlow : eps n ≤ torusU k g := hs.trans (by linarith : δ/1024 ≤ torusU k g)
  obtain ⟨W,hr,hw⟩ := hC n hn g hg hg' hlow
  refine ⟨W,?_,?_⟩
  · have hs' : ((n+1:ℕ):ℝ) ≤ Real.logb 2 (2/δ) * 24 := by push_cast;linarith
    have hd : C*(24:ℝ)^j ≤ (b:ℝ) := by exact_mod_cast (Nat.le_add_right (C*24^j) (12*(2*C+1)))
    have ha := Nat.cast_le (α := ℝ) |>.mpr hr
    rw [Nat.cast_mul,Nat.cast_pow] at ha
    apply ha.trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs' j)
      (Nat.cast_nonneg C)).trans
    rw [mul_pow,mul_comm ((Real.logb 2 (2/δ))^j),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (pow_nonneg (zero_le_one.trans h1) _)
  · apply le_trans _ hw
    have ha : C*(n+1)+2 ≤ n*(2*C+1) := by nlinarith
    apply le_trans _ (mono_eps ha)
    apply le_trans (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1)
      (show 12*(2*C+1) ≤ b from Nat.le_add_left _ _))
    rw [pow_mul,eps,pow_mul (2:ℝ),← one_pow (2*C+1) (M := ℝ),← div_pow]
    exact pow_le_pow_left₀ (by positivity) ht _

#print axioms haar_rank
end Assembly
end Cyclic.Sharp
