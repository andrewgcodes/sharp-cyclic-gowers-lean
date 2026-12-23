import SharpDescentFactor
import SharpTorus

/-!
# Lipschitz readout in low Fourier rank

For an L-Lipschitz function on the standard maximum-metric torus the
readout on e independent circles can be taken eL-Lipschitz, where e is
at most both the ambient dimension and the retained rational rank.
The construction is the conditional expectation on the factor itself.
No Fourier cutoff is required.
-/
noncomputable section
namespace Cyclic.Sharp.Readout
open MeasureTheory UnitAddTorus Finset
open scoped NNReal ComplexConjugate
set_option autoImplicit false

variable {d k j : ℕ} {f : Torus d → ℂ} {L : ℝ≥0} {η R : ℝ}

/-- The readout belongs to the closed unit disk, and its seminorm is
charged using the actual output dimension. -/
def LipTest (f : Torus d → ℂ) (L : ℝ≥0) (R η : ℝ) : Prop :=
  ∃ e ≤ d, (e:ℝ) ≤ R ∧ ∃ v : Fin e → Z d, LinearIndependent ℚ (fun i => rat (v i)) ∧
    ∃ F : Torus e → ℂ, LipschitzWith ((e:ℝ≥0)*L) F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
      η ≤ ‖∫ x, f x * conj (F (coord v x)) ∂haar d‖

lemma rank_dim (W : Finset (Z d)) : rank W ≤ d := by
  unfold rank
  exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi,Fintype.card_fin])

theorem lip_of_mass (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (W : Finset (Z d)) (hr : (rank W:ℝ) ≤ R) (hm : η ≤ mass (mFourierCoeff f) W) :
    LipTest f L R η := by
  obtain ⟨e,he,⟨B⟩⟩ := bounded_frame W
  obtain ⟨F,hF,hu,hc⟩ := B.decoder hf hb W (fun _ hk => Submodule.subset_span hk)
  exact ⟨e,he.trans (rank_dim W),(Nat.cast_le.mpr he).trans hr,B.row,B.independent,F,hF,
    hu,hm.trans hc⟩

/-- The bound in particular implies a linear cost dL independent of the
frequencies, of the size of the Fourier set and of the retained mass. -/
theorem LipTest.ambient (h : LipTest f L R η) :
    ∃ e ≤ d, (e:ℝ) ≤ R ∧ ∃ v : Fin e → Z d, LinearIndependent ℚ (fun i => rat (v i)) ∧
    ∃ F : Torus e → ℂ, LipschitzWith ((d:ℝ≥0)*L) F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
      η ≤ ‖∫ x, f x * conj (F (coord v x)) ∂haar d‖ := by
  obtain ⟨e,he,hr,v,hi,F,hF,hb,hc⟩ := h
  exact ⟨e,he,hr,v,hi,F,hF.weaken (by gcongr),hb,hc⟩

def LipStatement (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ (L : ℝ≥0) (f : Torus d → ℂ), LipschitzWith L f → (∀ x, ‖f x‖ ≤ 1) →
      δ ≤ torusU k f → LipTest f L (C * (Real.logb 2 (2/δ))^j) ((δ/2)^C)

/-- The mass exponent and dimension constant pass through unchanged. -/
theorem lip_of_rank (h : HaarRank k j) : LipStatement k j := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro d δ hδ hd L f hf hb hu
  obtain ⟨W,hr,hm⟩ := h d δ hδ hd f hf.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall hb) hu
  exact lip_of_mass hf hb W hr hm

theorem lip_u4 : LipStatement 4 2 := lip_of_rank haar_four
theorem lip_u3 : LipStatement 3 1 := lip_of_rank haar_three

#print axioms lip_of_mass
#print axioms LipTest.ambient
#print axioms lip_of_rank
#print axioms lip_u4
#print axioms lip_u3

end Cyclic.Sharp.Readout
