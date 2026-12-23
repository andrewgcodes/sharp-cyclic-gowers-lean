import SharpDescentAverage

/-! The conditional expectation on the character torus has no larger
supremum norm and the additive lift costs a factor of at most its
dimension in the Lipschitz seminorm. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open MeasureTheory UnitAddTorus Finset
open scoped NNReal ComplexConjugate
set_option autoImplicit false

variable {d e : ℕ} {S : Finset (Fin d)} {M : Submodule ℤ (Z d)}
    {f g : Torus d → ℂ} {L : ℝ≥0}

lemma Frame.constant_on_kernel (B : Frame M S e) {k : Z d} (hk : k ∈ M)
    (x : Torus d) (a : (project B.row).ker) : mFourier k (x+a.val) = mFourier k x := by
  obtain ⟨u,hu⟩ := B.generates _ hk
  have he : coord B.row (x+a.val) = coord B.row x := by
    change project B.row (x+a.val) = project B.row x
    rw [map_add,AddMonoidHom.mem_ker.mp a.property,add_zero]
  rw [← hu,← coord_character,← coord_character,he]

theorem Frame.average_coeff (B : Frame M S e) [CompactSpace (project B.row).ker]
    {μ : Measure (project B.row).ker} [IsProbabilityMeasure μ] (hf : Continuous f)
    {k : Z d} (hk : k ∈ M) :
    mFourierCoeff (average μ f) k = mFourierCoeff f k := by
  have he := average_pair (μ := μ) hf (mFourier (-k)).continuous
    (B.constant_on_kernel (M.neg_mem hk))
  simpa only [coeff_integral,mul_comm] using he

theorem Frame.retain (B : Frame M S e) [CompactSpace (project B.row).ker]
    {μ : Measure (project B.row).ker} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (hf : LipschitzWith L f) (W : Finset (Z d)) (hW : ∀ k ∈ W, k ∈ M) :
    mass (mFourierCoeff f) W ≤ ‖∫ x, f x * conj (average μ f x) ∂haar d‖ := by
  have he : mass (mFourierCoeff f) W = mass (mFourierCoeff (average μ f)) W := by
    apply sum_congr rfl
    intro k hk
    rw [B.average_coeff hf.continuous (hW k hk)]
  have hL : MemLp (average μ f) 2 (haar d) :=
    (average_lip hf).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,average_energy hf,Complex.norm_real,Real.norm_eq_abs]
  exact (torus_bessel hL _).trans (le_abs_self _)

theorem Frame.factor (B : Frame M S e) (hg : LipschitzWith L g)
    (hinv : ∀ x y, x-y ∈ (project B.row).ker → g x = g y) :
    ∃ F : Torus e → ℂ, LipschitzWith ((e:ℝ≥0)*L) F ∧ ∀ x, F (coord B.row x) = g x := by
  choose u hu hnorm using B.lift
  let F := fun y => g (u y)
  have he (x : Torus d) : F (project B.row x) = g x := by
    apply hinv
    rw [AddMonoidHom.mem_ker,map_sub,hu,sub_self]
  refine ⟨F,LipschitzWith.of_dist_le_mul ?_,he⟩
  intro x y
  let z := u (x-y)
  have h : project B.row (z + u y) = x := by
    rw [map_add,hu,hu,sub_add_cancel]
  have he' : F x = g (z+u y) := h ▸ he (z+u y)
  rw [he']
  apply (hg.dist_le_mul (z+u y) (u y)).trans
  rw [dist_add_self_left,dist_eq_norm_sub,NNReal.coe_mul,NNReal.coe_natCast]
  exact (mul_le_mul_of_nonneg_left (hnorm (x-y)) L.coe_nonneg).trans_eq (by ring)

/-- A genuine quotient decoder, with the full retained Fourier mass in
the correlation, including when the target dimension is zero. -/
theorem Frame.decoder (B : Frame M S e) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (W : Finset (Z d)) (hW : ∀ k ∈ W, k ∈ M) :
    ∃ F : Torus e → ℂ, LipschitzWith ((e:ℝ≥0)*L) F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
      mass (mFourierCoeff f) W ≤ ‖∫ x, f x * conj (F (coord B.row x)) ∂haar d‖ := by
  let : CompactSpace (project B.row).ker := kernel_compact B.row
  obtain ⟨μ,hμ,hleft⟩ := normalized (project B.row).ker
  obtain ⟨F,hF,he⟩ := B.factor (average_lip (μ := μ) hf)
    (fun _ _ h => average_eq μ _ h)
  refine ⟨F,hF,?_,?_⟩
  · intro y
    obtain ⟨x,hx,_⟩ := B.lift y
    change coord B.row x = y at hx
    rw [← hx,he]
    exact average_bdd hb x
  · simp only [he]
    exact B.retain hf W hW

#print axioms Frame.retain
#print axioms Frame.factor
#print axioms Frame.decoder

end Cyclic.Sharp.Readout
