import SharpLinkMeasurable
import SharpDenom
import SharpNetwork
import SharpPartners
import SharpShort
import SharpGowers

/-!
# Concentration of Fourier mass on arbitrary finite-dimensional tori

The fixed positive exponent precedes the dimension, threshold and
function. The output is a rational subspace, and the sum takes all
integer points of this subspace, including when it is infinite.
-/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset Module
open scoped Classical
set_option autoImplicit false

theorem grid_four : FiniteRank 4 2 :=
  Assembly.finite_four (@clear_cuts) Select.second (Select.first weighted) (Partners.fibre weighted)

theorem grid_three : FiniteRank 3 1 :=
  Assembly.finite_three (@clear_cuts) (Select.first weighted) (Partners.fibre weighted)

theorem haar_four : HaarRank 4 2 := Assembly.haar_rank (continuous_rank grid_four)
theorem haar_three : HaarRank 3 1 := Assembly.haar_rank (continuous_rank grid_three)

variable {j k d : ℕ}

def rationalMass (f : Torus d → ℂ) (W : Submodule ℚ (VecQ d)) : ℝ :=
  ∑' m : {m : Z d // rat m ∈ W}, ‖mFourierCoeff f m.val‖^2

theorem span_mass (f : Torus d → ℂ) (h : MemLp f 2 (haar d)) (S : Finset (Z d)) :
    mass (mFourierCoeff f) S ≤ rationalMass f (Submodule.span ℚ (rat '' (S : Set (Z d)))) := by
  let W := Submodule.span ℚ (rat '' (S : Set (Z d)))
  let e : ↥S ↪ {m : Z d // rat m ∈ W} :=
    ⟨fun x => ⟨x.val,Submodule.subset_span ⟨x.val,x.property,rfl⟩⟩,
      fun x y hxy => Subtype.ext (show x.val = y.val from
        congrArg (fun z : {m : Z d // rat m ∈ W} => z.val) hxy)⟩
  have ht := (torus_parseval h).summable.subtype (fun m => rat m ∈ W)
  apply le_trans _ (ht.sum_le_tsum (univ.map e) (fun _ _ => sq_nonneg _))
  rw [sum_map,mass,← sum_attach]
  exact le_of_eq (sum_congr (by ext; simp) (fun _ _ => rfl))

theorem rational_rank (h : HaarRank k j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
        (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU k f →
        ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W : ℝ) ≤ C * (Real.logb 2 (2/δ))^j ∧
          (δ/2)^C ≤ rationalMass f W := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro d δ hδ hd f hm hb hu
  obtain ⟨S,hs,hc⟩ := H d δ hδ hd f hm hb hu
  exact ⟨_,hs,hc.trans (span_mass f (MemLp.of_bound hm 1 hb) S)⟩

theorem torus_four :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
        (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU 4 f →
        ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W : ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          (δ/2)^C ≤ rationalMass f W :=
  rational_rank haar_four

theorem torus_three :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
        (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU 3 f →
        ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W : ℝ) ≤ C * Real.logb 2 (2/δ) ∧
          (δ/2)^C ≤ rationalMass f W := by
  simpa only [pow_one] using rational_rank haar_three

#print axioms grid_three
#print axioms grid_four
#print axioms torus_three
#print axioms torus_four
end Cyclic.Sharp
