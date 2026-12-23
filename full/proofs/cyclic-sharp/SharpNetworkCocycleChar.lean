import SharpNetworkCocyclePhase
import SharpDenomPrimitiveSkewDefs

/-! Represent the real character on the cover by an element of the
dual extension. Its integral projection is the negative skew column. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} (l₀ : MidFreq G)

variable (i : Primitive (count G 1) s) (hi : i.K ≤ (Mrat G χ).ker)

def dualProjection : Ext.Dual (M G χ) →+ Z s :=
  AddMonoidHom.mk' (fun ξ => i.dual ξ.label) (by
    intro ξ η
    rw [Ext.add_label,map_sub,map_add,dual_kills G χ i hi,sub_zero])

theorem dualProjection_measurable : Measurable (dualProjection G χ i hi) :=
  (measurable_of_countable i.dual).comp (Ext.measurable_label _)

theorem dualProjection_surjective : Function.Surjective (dualProjection G χ i hi) := by
  intro n
  exact ⟨Ext.mk (M G χ)ᵀ 0 (i.sectionDual n),i.dual_section n⟩

namespace Cocycle

lemma phase_whole {r : ℝ} (hr : Gowers.e r = 1) : ∃ k : ℤ, r = (k:ℝ) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hr
  refine ⟨k,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  rw [mul_comm (k:ℂ)] at hk
  exact mul_left_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk

lemma unitZ {a : ℕ} (j : Fin a) : realZ (Pi.single j 1) = axis j 1 := by
  funext k
  by_cases h : k = j <;> simp [realZ,axis,h]

lemma represent {a : ℕ} (F : Vec a →ₗ[ℝ] ℝ)
    (h : ∀ n : Z a, Gowers.e (F (realZ n)) = 1) :
    ∃ k : Z a, ∀ x, pairing k x = F x := by
  have hr (j : Fin a) : ∃ z : ℤ, F (axis j 1) = (z:ℝ) := by
    rw [← unitZ]
    exact phase_whole (h (Pi.single j 1))
  choose k hk using hr
  refine ⟨k,fun x => ?_⟩
  conv_rhs => rw [← unit_expansion x]
  rw [map_sum]
  change (∑ j, (k j:ℝ) * x j) = _
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,hk,smul_eq_mul,mul_comm]

def theta (z : Horiz G) : Middle G := (-(2:ℝ)⁻¹) • C G z z

def graphForm (z : Horiz G) : Horiz G →ₗ[ℝ] ℝ :=
  (obstruction G χ l₀).flip z + (action G χ).flip (theta G z)

lemma graphForm_apply (z a : Horiz G) :
    graphForm G χ l₀ z a = obstruction G χ l₀ a z +
      (((M G χ).map (fun j => (j:ℝ))) *ᵥ a) ⬝ᵥ theta G z := by
  rw [M_pair_real,← action_apply]
  rfl

lemma graphForm_graph (z : Horiz G) (m : Period G) :
    graphForm G χ l₀ z (realZ m) = exponent G χ U l₀ z (shiftVector G χ m) := by
  rw [graphForm_apply,M_pair_real,← M_pair,exponent_eq]
  simp only [shiftVector,theta,map_smul,smul_eq_mul]
  ring

lemma pair_formula (z : Horiz G) {k : Period G} (hk : ∀ a, pairing k a = graphForm G χ l₀ z a)
    (x : Cover G) :
    Ext.pair (M G χ) x.1 x.2 (theta G z) k = exponent G χ U l₀ z x := by
  rw [Ext.pair,exponent_eq]
  change pairing k x.1 + pairing x.2 (theta G z) - _ = _
  rw [hk,graphForm_apply]
  simp only [theta,map_smul,smul_eq_mul]
  ring

lemma char_period (hT : Radical G χ W T) {n : Period G} (hn : realZ n ∈ T) :
    ∃ k : Period G, (∀ a, pairing k a = graphForm G χ l₀ (realZ n) a) ∧
      ∀ x : Cover G, Gowers.e (exponent G χ U l₀ (realZ n) x) =
        Ext.char (Ext.lift (M G χ)ᵀ (theta G (realZ n),k)) (Ext.lift (M G χ) x) := by
  have hp (m : Period G) : Gowers.e (graphForm G χ l₀ (realZ n) (realZ m)) = 1 := by
    rw [graphForm_graph G χ U,periodic G χ U l₀ hT hn]
  obtain ⟨k,hk⟩ := represent _ hp
  refine ⟨k,hk,?_⟩
  rintro ⟨a,l⟩
  rw [Ext.char_lift,← pair_formula G χ U l₀ _ hk]

include hi in
lemma projected_column (j : Fin s) {k : Period G}
    (hk : ∀ a, pairing k a = graphForm G χ l₀ (i.re (axis j 1)) a) (θ : Middle G) :
    dualProjection G χ i hi (Ext.lift (M G χ)ᵀ (θ,k)) =
      (-skewMatrix G χ l₀ i hi) *ᵥ Pi.single j 1 := by
  change i.dual ((Ext.lift (M G χ)ᵀ (θ,k)).label) = _
  rw [Ext.lift_label,map_sub,dual_kills G χ i hi,sub_zero,Matrix.mulVec_single_one]
  funext a
  apply Int.cast_injective (α := ℝ)
  have he : (i.dual k a:ℝ) = pairing (i.dual k) (axis a 1) := by
    simp [pairing,axis,mul_ite]
  rw [he,i.dual_pairing,hk,graphForm_apply]
  have hz := primitive_mem G χ i hi (axis a 1)
  rw [kernel_eq,LinearMap.mem_ker,Matrix.mulVecLin_apply] at hz
  change _ = ((-skewMatrix G χ l₀ i hi) a j:ℝ)
  rw [hz,zero_dotProduct,add_zero,Matrix.neg_apply,Int.cast_neg,skew_entry,obstruction_skew]

#print axioms char_period
#print axioms projected_column
end Cocycle
#print axioms dualProjection_surjective
end Cyclic.Sharp.Vertical
end
