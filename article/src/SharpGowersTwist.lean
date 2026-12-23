import SharpGowersTwistEnergy
import SharpGowersMatrix
import SharpNetworkProjectionReal

/-!
A vertical two-step component with large normalized third cube mean
has low commutator rank. No bound on the matrix entries or auxiliary
supremum bound occurs in the conclusion.
-/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}

variable {n : ℕ}

theorem normSq_cell (f : Vec d → ℂ) :
    normSq f = ∫ x in Coord.cell d, ‖f x‖^2 := Ext.integral_rep (fun x => ‖f x‖^2)

theorem Conditions.coupling (h : Conditions M B θ f) (hn : normSq f ≤ 1)
    (hc : eps n ≤ ‖cubeMean f‖) :
    ∃ ν : Measure (Euclid.Four (Ext M)),
      Euclid.Coupling (MatrixCoeff.law (Ext.μ M) (weight B f)) ν (8*n) := by
  have hm : (∫ s, weight B f s ∂Ext.μ M) ≤ 1 := by
    rw [h.weight_mass]
    exact (pow_le_pow_left₀ (normSq_nonneg _) hn 2).trans_eq (one_pow _)
  have hs := hc.trans_eq (h.weight_square hn).symm
  exact ⟨_, MatrixCoeff.coupling_weak (Ext.μ M) h.measurable_weight h.weight_integrable
    weight_nonneg (h.weight_bound hn) hm hs h.vector h.vector_weak (h.vector_bound hn)
    h.vector_overlap⟩

theorem rank_bound :
    ∃ C : ℕ, ∀ {d n : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ} {θ : Z d → ℂ} {f : Vec d → ℂ},
      2 ≤ n → Conditions M B θ f → normSq f ≤ 1 → eps n ≤ ‖cubeMean f‖ → M.rank ≤ C*n := by
  obtain ⟨C,hC⟩ := Ext.rank_bound
  refine ⟨C*8,?_⟩
  intro d n M B θ f hn h hd hc
  obtain ⟨ν,hν⟩ := h.coupling hd hc
  rw [Nat.mul_assoc]
  exact hC (by omega) (withDensity_absolutelyContinuous _ _) hν

def scale (r : ℝ) (f : Vec d → ℂ) (x : Vec d) := (r:ℂ)*f x

theorem Conditions.scale_by (h : Conditions M B θ f) (r : ℝ) :
    Conditions M B θ (scale r f) where
  measurable_pairing := h.measurable_pairing
  add_left := h.add_left
  add_right := h.add_right
  matrix := h.matrix
  norm_phase := h.norm_phase
  measurable := measurable_const.mul h.measurable
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    refine ⟨‖(r:ℂ)‖*C,fun x => ?_⟩
    rw [scale,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  shift x k := by rw [scale,h.shift x k,scale]; ring

theorem scale_norm (r : ℝ) (f : Vec d → ℂ) :
    normSq (scale r f) = r^2 * normSq f := by
  simp only [normSq,scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul]

theorem scale_mean (r : ℝ) (f : Vec d → ℂ) :
    cubeMean (scale r f) = (r:ℂ)^8 * cubeMean f := by
  have he (u : Fin 3 → Vec d) (x : Vec d) :
      Gowers.cube (fun _ => scale r f) u x = (r:ℂ)^8 * Gowers.cube (fun _ => f) u x := by
    simp only [Gowers.cube,scale,Gowers.twist_mul,Gowers.twist_real,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_finset,Fintype.card_fin]
    rfl
  simp only [cubeMean,he,integral_const_mul]

theorem Conditions.cube_zero (h : Conditions M B θ f) (hn : normSq f = 0) :
    ‖cubeMean f‖ = 0 := by
  have hv (s : Ext M) : h.vector s = 0 := by
    have he := (h.vector_norm s).trans hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hw (s : Ext M) : weight B f s = 0 := by
    simpa only [sub_zero,hv,inner_zero_left,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      (h.vector_overlap s 0).symm
  rw [← h.weight_square (hn.le.trans zero_le_one)]
  simp [hw]

theorem relative_bound :
    ∃ C : ℕ, ∀ {d n : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ} {θ : Z d → ℂ} {f : Vec d → ℂ},
      2 ≤ n → Conditions M B θ f → C*n < M.rank → ‖cubeMean f‖ ≤ eps n * normSq f ^ 4 := by
  obtain ⟨C,hC⟩ := rank_bound
  refine ⟨C,?_⟩
  intro d n M B θ f hn h hr
  rcases (normSq_nonneg f).eq_or_lt with he|he
  · rw [h.cube_zero he.symm, ← he]; simp
  let r := (Real.sqrt (normSq f))⁻¹
  have h2 : r^2 = (normSq f)⁻¹ := by rw [show r = _ from rfl,inv_pow, Real.sq_sqrt he.le]
  have hnorm : normSq (scale r f) ≤ 1 := by
    rw [scale_norm,h2,inv_mul_cancel₀ he.ne']
  have hc : ‖cubeMean (scale r f)‖ < eps n :=
    lt_of_not_ge fun ht => hr.not_ge (hC hn (h.scale_by _) hnorm ht)
  rw [scale_mean,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    show (8:ℕ) = 2*4 by decide,pow_mul,sq_abs,h2,inv_pow,inv_mul_lt_iff₀] at hc
  · simpa only [mul_comm] using hc.le
  · positivity

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem shifted_condition (s : Ext M) : Conditions M B θ (shifted B s f) where
  measurable_pairing := h.measurable_pairing
  add_left := h.add_left
  add_right := h.add_right
  matrix := h.matrix
  norm_phase := h.norm_phase
  measurable := by
    have he : Measurable (fun x => B (Ext.rep s.base) x) := h.measurable_pairing.of_uncurry_left
    have hd : Measurable (dot s.label) := dot_measurable.of_uncurry_left
    exact (e_measurable.comp (he.add hd).neg).mul
      (h.measurable.comp (measurable_id.add measurable_const))
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    exact ⟨C, fun x => by rw [shifted,norm_action]; exact hC _⟩
  shift := h.preserves _ _

theorem vector_projective (s t : Ext M) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (h.shifted_condition t).vector s = c • h.vector (s+t) := by
  obtain ⟨c,hc,he⟩ := h.projective s t
  refine ⟨c,hc,Lp.ext ?_⟩
  filter_upwards [(h.shifted_condition t).vector_ae s,h.vector_ae (s+t),
    Lp.coeFn_smul c (h.vector (s+t))] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, he]
  rfl

theorem weight_general (s : Ext M) : weight B f s ≤ normSq f ^ 2 := by
  have he := h.vector_overlap s 0
  rw [sub_zero] at he
  rw [← he]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2)
  rw [mul_pow,h.vector_norm,h.vector_norm,sq]

theorem cube_le : ‖cubeMean f‖ ≤ normSq f ^ 4 := by
  rcases (normSq_nonneg f).eq_or_lt with he|he
  · rw [h.cube_zero he.symm]; positivity
  let r := (Real.sqrt (normSq f))⁻¹
  have h2 : r^2 = (normSq f)⁻¹ := by rw [show r = _ from rfl,inv_pow,Real.sq_sqrt he.le]
  have hnorm : normSq (scale r f) = 1 := by
    rw [scale_norm,h2,inv_mul_cancel₀ he.ne']
  have hs := h.scale_by r
  have hu : ‖cubeMean (scale r f)‖ ≤ 1 := by
    rw [← hs.weight_square hnorm.le]
    have hm := integral_mono (hs.weight_square_integrable hnorm.le) hs.weight_integrable
      (fun s => by
        rw [sq]
        exact mul_le_of_le_one_right (weight_nonneg _) (hs.weight_bound hnorm.le s))
    exact hm.trans_eq (by rw [hs.weight_mass,hnorm,one_pow])
  rw [scale_mean,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    show (8:ℕ) = 2*4 by decide,pow_mul,sq_abs,h2,inv_pow,inv_mul_le_iff₀ (by positivity),
    mul_one] at hu
  exact hu

end Conditions
#print axioms Conditions.cube_le
#print axioms Conditions.vector_projective
#print axioms Conditions.coupling
#print axioms rank_bound
#print axioms relative_bound
end Cyclic.Sharp.Twist
