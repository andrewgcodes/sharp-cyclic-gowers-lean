import OrdersDescentNoise
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier inversion in one auxiliary base displacement. Edge frequencies
are forced equal without any truncation of the vertex functions. -/
noncomputable section
namespace Cyclic.Orders.Nil.Noise
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar coeff_integral)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a t : ℕ}
attribute [local instance] vertexBorel edgeBorel

instance edgeSFinite (a t : ℕ) : SFinite (edgeHaar a t) := by
  have : SigmaFinite (edgeHaar a t) := IsFiniteMeasure.toSigmaFinite _
  infer_instance

def weight (v : Vertex a → ℂ) := ∏ w, Gowers.twist w.card (v w)

lemma weight_cont {X : Type} [TopologicalSpace X] {f : X → Vertex a → ℂ}
    (hf : ∀ w, Continuous fun x => f x w) : Continuous fun x => weight (f x) := by
  apply continuous_finsetProd
  intro w _
  unfold Gowers.twist
  split
  · exact hf w
  · exact Complex.continuous_conj.comp (hf w)

lemma weight_norm (v : Vertex a → ℂ) : ‖weight v‖ = ∏ w, ‖v w‖ := by
  simp only [weight,norm_prod,Gowers.norm_twist]

lemma subset (v : Vertex a → ℂ) (hv : ∀ w, ‖v w‖ ≤ 1) (S : Finset (Vertex a)) :
    ‖weight v‖ ≤ ∏ w ∈ S, ‖v w‖ := by
  rw [weight_norm]
  exact prod_le_prod_of_subset_of_le_one (subset_univ S) (fun _ _ => norm_nonneg _)
    (fun w _ _ => hv w)

lemma pair (ha : 1 ≤ a) (v : Vertex a → ℂ) (hv : ∀ w, ‖v w‖ ≤ 1) :
    ‖weight v‖ ≤ (‖v ∅‖^2 + ‖v univ‖^2)/2 := by
  have hne : (∅ : Vertex a) ≠ univ := by
    intro h
    have he := congrArg card h
    simp only [card_empty, card_univ, Fintype.card_fin] at he
    omega
  have h := subset v hv {∅, univ}
  rw [prod_insert (by simpa using hne), prod_singleton] at h
  linarith only [h, sq_nonneg (‖v ∅‖ - ‖v univ‖)]

variable (f : Vertex a → Torus t → ℂ)

def aux (u : Torus t) := ∫ z : EdgeNoise a t,
  weight (fun w => f w (spread a t (u,z) w)) ∂edgeHaar a t

def term (χ : Z t) := weight (fun w => mFourierCoeff (f w) χ)

variable (hf : ∀ w, Continuous (f w)) (hb : ∀ w x, ‖f w x‖ ≤ 1)

include hf in
theorem cont_aux : Continuous (aux f) := by
  have h : Continuous (Function.uncurry (fun (u : Torus t) (z : EdgeNoise a t) =>
      weight (fun w => f w (spread a t (u,z) w)))) :=
    weight_cont (f := fun p : Torus t × EdgeNoise a t =>
      fun w => f w (spread a t p w))
      (fun w => (hf w).comp ((continuous_apply w).comp (cont a t)))
  simpa only [Measure.restrict_univ, aux] using!
    continuous_parametric_integral_of_continuous (μ := edgeHaar a t) h isCompact_univ

include hf in
theorem aux_coeff (χ : Z t) : mFourierCoeff (aux f) χ = term f χ := by
  let u (w : Vertex a) (x : Torus t) := Gowers.twist w.card (mFourier (-χ) x * f w x)
  let P (q : Vertex a → Torus t) := ∏ w, u w (q w)
  have hP : Continuous P :=
    weight_cont (f := fun q : Vertex a → Torus t => fun w => mFourier (-χ) (q w) * f w (q w))
      (fun w => ((mFourier (-χ)).continuous.mul (hf w)).comp (continuous_apply w))
  have he (p : Torus t × EdgeNoise a t) : P (spread a t p) =
      mFourier (-χ) p.1 * weight (fun w => f w (spread a t p w)) := by
    simp only [P,u,Gowers.twist_mul,prod_mul_distrib,character,weight]
  calc
    _ = ∫ p, P (spread a t p) ∂(haar t).prod (edgeHaar a t) := by
      rw [coeff_integral, integral_prod (fun p => P (spread a t p)) ((hP.comp (cont a t)).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
      simp only [he, integral_const_mul,aux]
    _ = ∫ q, P q ∂vertexHaar a t := by
      rw [← (preserving a t).map_eq,
        integral_map (preserving a t).measurable.aemeasurable hP.aestronglyMeasurable]
    _ = _ := by
      rw [show (∫ q, P q ∂vertexHaar a t) =
          ∏ w, ∫ x, u w x ∂haar t from
        integral_fintype_prod_eq_prod (E := fun _ : Vertex a => Torus t)
          (μ := fun _ => haar t) u]
      refine prod_congr rfl fun w _ => ?_
      simp only [u,coeff_integral,Gowers.twist]
      by_cases hw : w.card % 2 = 0
      · simp only [if_pos hw]
      · simp only [if_neg hw, integral_conj]

include hb in
lemma bounded_coeff (w : Vertex a) (χ : Z t) : ‖mFourierCoeff (f w) χ‖ ≤ 1 := by
  rw [coeff_integral]
  have hh (x : Torus t) : ‖mFourier (-χ) x * f w x‖ ≤ 1 := by
    rw [norm_mul, Sharp.Readout.character_dot, Circle.norm_coe, one_mul]
    exact hb _ _
  simpa using norm_integral_le_of_norm_le_const (μ := haar t)
    (f := fun x => mFourier (-χ) x * f w x) (Filter.Eventually.of_forall hh)

include hf hb in
lemma bound_squares (w : Vertex a) (S : Finset (Z t)) :
    ∑ χ ∈ S, ‖mFourierCoeff (f w) χ‖^2 ≤ 1 := by
  have hm : MemLp (f w) 2 (haar t) :=
    MemLp.of_bound (hf w).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb w))
  refine (Sharp.torus_bessel hm S).trans ?_
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const 1) (Filter.Eventually.of_forall fun x =>
      pow_le_one₀ (norm_nonneg _) (hb _ x))).trans_eq (by simp)

include hf hb in
theorem absolute (ha : 1 ≤ a) (S : Finset (Z t)) : ∑ χ ∈ S, ‖term f χ‖ ≤ 1 := by
  refine (sum_le_sum (s := S) (fun χ _ => pair ha (fun w => mFourierCoeff (f w) χ)
    (fun w => bounded_coeff f hb w χ))).trans ?_
  rw [← sum_div, sum_add_distrib]
  linarith only [bound_squares f hf hb ∅ S, bound_squares f hf hb univ S]

include hf hb in
theorem formula (ha : 1 ≤ a) :
    HasSum (term f) (∫ z, weight (fun w => f w (mask z w)) ∂edgeHaar a t) := by
  let F : C(Torus t,ℂ) := ⟨aux f, cont_aux f hf⟩
  have hs : Summable (mFourierCoeff F) := by
    apply Summable.of_norm
    apply summable_of_sum_le (c := 1) (fun _ => norm_nonneg _)
    intro S
    change (∑ χ ∈ S, ‖mFourierCoeff (aux f) χ‖) ≤ 1
    simp only [aux_coeff f hf]
    exact absolute f hf hb ha S
  have h := hasSum_mFourier_series_apply_of_summable hs 0
  change HasSum (fun χ => mFourierCoeff (aux f) χ • mFourier χ (0 : Torus t)) (aux f 0) at h
  simpa only [aux_coeff f hf, Sharp.torus_char_zero, smul_eq_mul, mul_one, aux, spread_apply,
    ite_self, zero_add] using h

#print axioms aux_coeff
#print axioms formula
end Cyclic.Orders.Nil.Noise
end
