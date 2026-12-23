import SharpGowersSectionFourier

/-! Disintegrate the squared second derivative into autocorrelations on
torus cosets. The section need not be an additive function. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}
variable {t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
variable {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}
open Gowers (delta)
open UnitAddTorus

def packet (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (q : Ext M × Ext M) (x : Ext M) (z : Torus t) :=
  conj (square Q q (Ext.sectionRep x + v z))

def shell (Q : Cover d m → ℂ) (q : Ext M × Ext M) (x : Ext M) :=
  ‖square Q q (Ext.sectionRep x)‖^2

def testWeight (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (q : Ext M × Ext M) (k : Z t) (x : Ext M) :=
  ‖mFourierCoeff (packet Q v q x) k‖^2

theorem cross_int_generic {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Torus t → ℂ} (hf : Measurable (Function.uncurry f)) (z : Torus t)
    (h1 : Integrable (fun p : X × Torus t => ‖f p.1 p.2‖^2) (μ.prod (haar t)))
    (h2 : Integrable (fun p : X × Torus t => ‖f p.1 (p.2 + z)‖^2) (μ.prod (haar t))) :
    Integrable (Function.uncurry fun x y => conj (f x y) * f x (y+z)) (μ.prod (haar t)) := by
  have ht : Measurable (fun p : X × Torus t => (p.1,p.2+z)) := by fun_prop
  have he : Measurable (fun p : X × Torus t => f p.1 (p.2+z)) := hf.comp ht
  refine (Overlap.cross_int_of_sq he hf h2 h1).congr (Eventually.of_forall fun p => ?_)
  exact mul_comm (f p.1 (p.2+z)) (conj (f p.1 p.2))

namespace Radial
variable (h : Radial M P Q v)
include h

theorem square_bound (q : Ext M × Ext M) (x : Cover d m) : ‖square Q q x‖ ≤ ‖Q x‖ := by
  simp only [square,delta,norm_mul,Complex.norm_conj]
  apply le_trans (mul_le_of_le_one_right (by positivity) (mul_le_one₀
    (h.one _) (norm_nonneg _) (h.one _)))
  exact mul_le_of_le_one_right (norm_nonneg _) (h.one _)

theorem shell_meas (q : Ext M × Ext M) : Measurable (shell Q q) := by
  have hm := h.meas
  unfold shell square delta
  fun_prop

theorem shell_integrable (q : Ext M × Ext M) : Integrable (shell Q q) (Ext.μ M) := by
  apply h.integrable.mono' (h.shell_meas q).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [shell,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.square_bound q _) _

theorem packet_unit (q : Ext M × Ext M) (x : Ext M) (z : Torus t) :
    ‖packet Q v q x z‖ ≤ 1 := by
  rw [packet,Complex.norm_conj]
  exact (h.square_bound _ _).trans (h.one _)

theorem packet_meas (q : Ext M × Ext M) : Measurable (Function.uncurry (packet Q v q)) := by
  have hm := h.meas
  have hv := h.measurable
  unfold Function.uncurry packet square delta
  fun_prop

theorem packet_sq (q : Ext M × Ext M) (x : Ext M) (z : Torus t) :
    ‖packet Q v q x z‖^2 = shell Q q (x+Ext.lift M (v z)) := by
  obtain ⟨n,he⟩ := same_lift (M := M)
    (x := Ext.sectionRep x + v z) (y := Ext.sectionRep (x+Ext.lift M (v z)))
    (by rw [map_add,Ext.lift_sectionRep,Ext.lift_sectionRep])
  rw [packet,Complex.norm_conj,he,shell]
  unfold square
  rw [h.toData.second_shift,norm_mul,
    secondPhase_norm,one_mul]


theorem lift_meas : Measurable (fun y => Ext.lift M (v y)) :=
  (Ext.measurable_lift M).comp h.measurable

theorem packet_int (q : Ext M × Ext M) {r : Torus t → Torus t} (hr : Measurable r) :
    Integrable (fun p : Ext M × Torus t => ‖packet Q v q p.1 (r p.2)‖^2)
      ((Ext.μ M).prod (haar t)) := by
  have he := Overlap.shifted_int (ν := haar t) (h.shell_meas q)
    (h.shell_integrable q) (fun u => Ext.lift M (v (r u))) (h.lift_meas.comp hr)
  simp only [h.packet_sq]
  exact he.swap

theorem packet_total (q : Ext M × Ext M) :
    (∫ x, ∫ y, ‖packet Q v q x y‖^2 ∂haar t ∂Ext.μ M) = ∫ x, shell Q q x ∂Ext.μ M := by
  have hi : Integrable (Function.uncurry fun x y => ‖packet Q v q x y‖^2)
      ((Ext.μ M).prod (haar t)) := h.packet_int q (r := fun y => y) measurable_id
  rw [integral_integral_swap hi]
  have ht (y : Torus t) : (∫ x, ‖packet Q v q x y‖^2 ∂Ext.μ M) =
      ∫ x, shell Q q x ∂Ext.μ M := by
    simp only [h.packet_sq,add_comm _ (Ext.lift M (v y))]
    exact integral_add_left_eq_self (shell Q q) _
  simp only [ht,integral_const,probReal_univ,one_smul]

theorem packet_cross_int (q : Ext M × Ext M) (z : Torus t) :
    Integrable (Function.uncurry fun x y =>
        conj (packet Q v q x y) * packet Q v q x (y+z)) ((Ext.μ M).prod (haar t)) := by
  exact cross_int_generic (h.packet_meas q) z
    (h.packet_int q (r := fun y => y) measurable_id)
    (h.packet_int q (r := fun y => y+z) (by fun_prop))

theorem third_lift (q : Ext M × Ext M) (z : Torus t) (x : Cover d m) :
    delta (v z) (square Q q) x =
    delta (v z) (square Q q) (Ext.sectionRep (Ext.lift M x)) := by
  obtain ⟨n,hn⟩ := same_lift (Ext.lift_sectionRep (Ext.lift M x)).symm
  exact (congrArg (delta (v z) (square Q q)) hn).trans (h.toData.periodic3 _ _ _ _ _)

theorem packet_cross (q : Ext M × Ext M) (z y : Torus t) (x : Ext M) :
    conj (packet Q v q x y) * packet Q v q x (y+z) =
    delta (v z) (square Q q) (Ext.sectionRep (x+Ext.lift M (v y))) := by
  rw [packet,packet,Complex.conj_conj]
  have he := h.third_lift q z (Ext.sectionRep x+v y)
  rw [map_add,Ext.lift_sectionRep] at he
  rw [← he,delta]
  unfold square
  rw [h.compatible]

theorem row_mean (q : Ext M × Ext M) (z : Torus t) :
    (∫ x, Twist.ac (packet Q v q x) z ∂Ext.μ M) = row M Q v z q := by
  unfold Twist.ac
  rw [integral_integral_swap (h.packet_cross_int q z)]
  have ht (y : Torus t) :
      (∫ x, conj (packet Q v q x y) * packet Q v q x (y+z) ∂Ext.μ M) = row M Q v z q := by
    simp only [h.packet_cross,add_comm _ (Ext.lift M (v y))]
    exact integral_add_left_eq_self
      (fun x => delta (v z) (square Q q) (Ext.sectionRep x)) _
  simp only [ht,integral_const,probReal_univ,one_smul]

theorem row_measurable : Measurable (Function.uncurry (row M Q v)) := by
  have hv := h.measurable
  have hm := h.meas
  have he : Measurable (fun p : (Torus t × Ext M × Ext M) × Ext M =>
      delta (v p.1.1) (square Q p.1.2) (Ext.sectionRep p.2)) := by
    unfold square delta
    fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable

end Radial
#print axioms Radial.row_mean
#print axioms Radial.packet_total
end Cyclic.Sharp.Lifted
