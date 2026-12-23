import SharpDescentCube
import SharpDescentMass

/-!
# Quadratic Fourier rank is necessary on tori

One horizontal circle encodes two blocks of r digits. The remaining
r² coordinates carry their pairwise products as vertical frequencies.
For fixed r the Fourier mass on every affine subspace of smaller
rational dimension is arbitrarily small, even though the fourth
uniformity norm is bounded below independently of the digit resolution.
-/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory UnitAddTorus Finset
set_option autoImplicit false

theorem avg_lower (r : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    eps (5*(8*r+6)) ≤ ‖torusAvg 4 (exampleFn r (8*M))‖ := by
  have hm : Measurable (exampleFn r (8*M)) := signal_meas _
  have hb : ∀ x, ‖exampleFn r (8*M) x‖ ≤ 1 := signal_norm (by omega) _
  have hi := cubeFn_integrable hm hb 4
  rw [torusAvg_prod 4 hm hb]
  apply le_trans _ (Complex.re_le_norm _)
  refine le_trans ?_ (integral_re hi).le
  rw [← source_volume r hM,← integral_indicator_one (source_meas r M)]
  exact integral_mono ((integrable_const (1:ℝ)).indicator (source_meas r M)) hi.re
    (fun z => cube_seed hM z)

theorem uniformity (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) :
    eps (5*r) ≤ torusU 4 (exampleFn r (8*M)) := by
  rw [torusU,Real.le_rpow_inv_iff_of_pos (by unfold eps; positivity) (norm_nonneg _)
    (by positivity)]
  apply le_trans _ (avg_lower r hM)
  unfold eps
  rw [show (2:ℝ)^4 = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow,one_pow,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Every affine rational slice of dimension below r² carries mass at
most 2/M. The affine dimension of a finite set S is the rank of S−S. -/
theorem example4_sharp (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) :
    ∃ f : Torus (r^2+1) → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      eps (5*r) ≤ torusU 4 f ∧
      ∀ S : Finset (Z (r^2+1)), rank (diff S) < r^2 → mass (mFourierCoeff f) S ≤ 2/(M:ℝ) := by
  have hd : r^2+1 = dim r := by rw [sq]
  rw [hd]
  exact ⟨exampleFn r (8*M),signal_meas _,signal_norm (by omega) _,uniformity r M hr hM,
    fun S h => small_mass hM S h⟩

theorem example4 (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) :
    ∃ f : Torus (r^2+1) → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      eps (80*r) ≤ torusU 4 f ∧
      ∀ S : Finset (Z (r^2+1)), rank (diff S) < r^2 → mass (mFourierCoeff f) S ≤ 2/(M:ℝ) := by
  obtain ⟨f,hf,hb,hu,hm⟩ := example4_sharp r M hr hM
  exact ⟨f,hf,hb,(div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))).trans hu,hm⟩

theorem arbitrary_mass (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ f : Torus (r^2+1) → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      eps (5*r) ≤ torusU 4 f ∧
      ∀ S : Finset (Z (r^2+1)), rank (diff S) < r^2 → mass (mFourierCoeff f) S < η := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/η)
  have hp := lt_trans (by positivity : (0:ℝ) < 2/η) hM
  obtain ⟨f,hf,hb,hu,hm⟩ := example4_sharp r M hr (Nat.cast_pos.mp hp)
  refine ⟨f,hf,hb,hu,fun S h => (hm S h).trans_lt ?_⟩
  rw [div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ hη).mp hM

lemma affine_rank_le {d : ℕ} (W : Submodule ℚ (VecQ d)) (q : VecQ d) (S : Finset (Z d))
    (h : ∀ k ∈ S, rat k - q ∈ W) : rank (diff S) ≤ Module.finrank ℚ W := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp hk
  have he : rat (i-j) = rat i - q - (rat j - q) := by
    funext t
    simp [rat]
  rw [he]
  exact W.sub_mem (h i hi) (h j hj)

lemma rank_diff_le {d : ℕ} (S : Finset (Z d)) : rank (diff S) ≤ rank S := by
  exact affine_rank_le (Submodule.span ℚ (rat '' (S : Set (Z d)))) 0 S
    (fun k hk => by rw [sub_zero]; exact Submodule.subset_span ⟨k,hk,rfl⟩)

/-- The same upper bound on the sum over the whole affine slice,
including infinite slices and arbitrary rational translates. -/
theorem affine4 (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) :
    ∃ f : Torus (r^2+1) → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      eps (5*r) ≤ torusU 4 f ∧
      ∀ (W : Submodule ℚ (VecQ (r^2+1))) (q : VecQ (r^2+1)), Module.finrank ℚ W < r^2 →
        (∑' k : {k : Z (r^2+1) // rat k - q ∈ W}, ‖mFourierCoeff f k.val‖^2) ≤ 2/(M:ℝ) := by
  obtain ⟨f,hf,hb,hu,hm⟩ := example4_sharp r M hr hM
  refine ⟨f,hf,hb,hu,?_⟩
  intro W q hW
  have hL : MemLp f 2 (haar (r^2+1)) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  apply ((torus_parseval hL).summable.subtype (fun k => rat k - q ∈ W)).tsum_le_of_sum_le
  intro S
  let e := Function.Embedding.subtype (fun k : Z (r^2+1) => rat k - q ∈ W)
  have hS : ∀ k ∈ S.map e, rat k - q ∈ W := by
    intro k hk
    obtain ⟨t,_,rfl⟩ := mem_map.mp hk
    exact t.property
  have h := hm _ ((affine_rank_le W q (S.map e) hS).trans_lt hW)
  rw [mass,sum_map] at h
  exact h

#print axioms avg_lower
#print axioms example4_sharp
#print axioms example4
#print axioms arbitrary_mass
#print axioms affine4

end Cyclic.Sharp.Lower
