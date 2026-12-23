import SharpDescentClip
import SharpTorus

/-!
# Correlation with functions of independent characters on the torus

Rank means rational dimension of the integer frequencies. The readout
is continuous, bounded by one and Lipschitz in the maximum circle metric.
Here its Lipschitz constant may depend on the selected frequencies.
-/
noncomputable section
namespace Cyclic.Sharp.Readout
open MeasureTheory UnitAddTorus Finset
open scoped NNReal ComplexConjugate
set_option autoImplicit false

variable {d k j : ℕ} {η R : ℝ} {f : Torus d → ℂ}

def Test (f : Torus d → ℂ) (R η : ℝ) : Prop :=
  ∃ e : ℕ, (e:ℝ) ≤ R ∧ ∃ v : Fin e → Z d, LinearIndependent ℚ (fun i => rat (v i)) ∧
    ∃ (F : Torus e → ℂ) (L : ℝ≥0), LipschitzWith L F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
      η ≤ ‖∫ x, f x * conj (F (coord v x)) ∂haar d‖

lemma Test.mono {R' η' : ℝ} (h : Test f R η) (hd : R ≤ R') (he : η' ≤ η) : Test f R' η' := by
  obtain ⟨e,h₁,v,hi,F,L,hl,hb,hc⟩ := h
  exact ⟨e,h₁.trans hd,v,hi,F,L,hl,hb,he.trans hc⟩

theorem of_mass (hf : AEStronglyMeasurable f (haar d)) (hb : ∀ᵐ x ∂haar d, ‖f x‖ ≤ 1)
    (W : Finset (Z d)) (hm : η ≤ mass (mFourierCoeff f) W) : Test f (rank W) (η/4) := by
  obtain ⟨e,he,v,u,hi,hu⟩ := coordinates W
  refine ⟨e,Nat.cast_le.mpr he,v,hi,_,_,readout_lip W (mFourierCoeff f) u,
    fun _ => Coord.norm_clip _,?_⟩
  simp only [reduce_eq W _ v u hu]
  exact (div_le_div_of_nonneg_right hm (by norm_num)).trans (correlation hf hb W)

def Statement (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
      (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU k f →
      Test f (C * (Real.logb 2 (2/δ))^j) ((δ/2)^C)

theorem of_rank (h : HaarRank k j) : Statement k j := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+2,by omega,?_⟩
  intro d δ hδ h₁ f hf hb hu
  obtain ⟨W,hw,hm⟩ := h d δ hδ h₁ f hf hb hu
  apply (of_mass hf hb W hm).mono
  · have hl : 0 ≤ Real.logb 2 (2/δ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr (by linarith))
    exact hw.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
  · rw [pow_add,div_eq_mul_inv ((δ/2)^C)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (by linarith : δ/2 ≤ 1/2) 2).trans_eq (by norm_num)

theorem u4 : Statement 4 2 := of_rank haar_four
theorem u3 : Statement 3 1 := of_rank haar_three

#print axioms of_mass
#print axioms of_rank
#print axioms u4
#print axioms u3

end Cyclic.Sharp.Readout
