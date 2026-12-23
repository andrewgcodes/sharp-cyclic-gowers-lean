import OrdersShortExactFourFlag

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

open Metric

lemma bounded_basis [FiniteDimensional ℝ E] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ i x, |b.coord i x| ≤ ‖x‖ := by
  let d := finrank ℝ E
  let e := finBasis ℝ E
  have hcont : Continuous (fun v : Fin d → E => |e.det v|) := by
    apply Continuous.abs
    change Continuous fun v : Fin d → E => (e.toMatrix v).det
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨v,hv,hmax⟩ := (isCompact_closedBall (0 : Fin d → E) 1).exists_isMaxOn
    ⟨0,by simp⟩ hcont.continuousOn
  have hunit : ∀ i, ‖v i‖ ≤ 1 := fun i => (norm_le_pi_norm _ i).trans (by simpa using hv)
  have hdet : 0 < |e.det v| := by
    let c := (‖(e : Fin d → E)‖+1)⁻¹
    have hc : 0 < c := by unfold c;positivity
    have hmem : c • (e : Fin d → E) ∈ closedBall 0 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      unfold c
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    apply lt_of_lt_of_le _ (hmax hmem)
    change 0 < |e.det (fun i => c • e i)|
    rw [e.det.map_smul_univ (fun _ => c),e.det_self,smul_eq_mul,prod_const]
    positivity
  obtain ⟨hli,hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hdet))
  let b := Basis.mk hli hsp.ge
  refine ⟨b,fun i => by simpa only [b,Basis.mk_apply] using hunit i,?_⟩
  have he (i : Fin d) (y : E) (hy : ‖y‖ ≤ 1) : |b.coord i y| ≤ 1 := by
    have hm : Function.update v i y ∈ closedBall 0 1 := by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · simpa [hj] using hy
      · simpa [hj] using hunit j
    have hu := hmax hm
    have hu' : |e.det v * b.coord i y| ≤ |e.det v| := by
      have h := LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) y
      change e.det v * b.coord i y = e.det (Function.update v i y) at h
      rw [h]
      exact hu
    rw [abs_mul] at hu'
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hdet
  intro i x
  by_cases h : x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have h' := he i (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne'])
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ‖x‖⁻¹),
    inv_mul_le_iff₀ hp,mul_one] at h'
  exact h'

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma extend_coord [FiniteDimensional ℝ E] (V : Submodule ℝ E) (l : V →ₗ[ℝ] ℝ)
    (h : ∀ x, |l x| ≤ ‖x‖) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x : V, g x = l x) ∧ ∀ x, ‖g x‖ ≤ ‖x‖ := by
  let f : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  have hb (x : V) : ‖f x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul,Real.norm_eq_abs]
    exact h x
  have hf := f.opNorm_le_bound zero_le_one hb
  obtain ⟨g,hg,hg'⟩ := exists_extension_norm_eq V f
  exact ⟨g.toLinearMap,hg,fun x =>
    (g.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hg'.trans_le hf))⟩

lemma compare_norm [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    ∃ f : E →ₗ[ℝ] Space (finrank ℝ V), (∀ x, ‖f x‖ ≤ ((finrank ℝ V:ℝ)+1)*‖x‖) ∧
      ∀ x ∈ V, ‖x‖ ≤ ((finrank ℝ V:ℝ)+1)*‖f x‖ := by
  obtain ⟨b,hb,hb'⟩ := bounded_basis (E := V)
  let d := finrank ℝ V
  choose c hc hh using fun i => extend_coord V (b.coord i) (hb' i)
  let f : E →ₗ[ℝ] Space d := (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.pi c)
  refine ⟨f,?_,?_⟩
  · intro x
    change ‖f x‖ ≤ ((d:ℝ)+1)*‖x‖
    rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    change (∑ i : Fin d, ‖c i x‖^2) ≤ _
    apply (sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i x) 2)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
  intro x hx
  let y : V := ⟨x,hx⟩
  have h (i) : ‖b.repr y i • b i‖ ≤ ‖f x‖ := by
    rw [norm_smul]
    apply (mul_le_of_le_one_right (by positivity) (hb i)).trans
    have hu : c i x = b.repr y i := hc i y
    rw [← hu]
    exact PiLp.norm_apply_le (f x) i
  have hu := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => h i)
  rw [b.sum_repr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

#print axioms compare_norm
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
