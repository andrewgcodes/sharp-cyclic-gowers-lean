import SharpNetworkGCSIntegration
import SharpNetworkGCSFaces

/-! Haar decoupling of the two faces. Once the upper face is periodic,
its translated integral is independent of the starting base. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

namespace Reflection
variable {F : Family d} {θ : Phases d}

def faceAvg (i : Fin 3) (F : Family d) (h : Fin 2 → Torus d) :=
  ∫ x, Gowers.face i F (fun j => Ext.rep (fill i 0 h j)) (Ext.rep x) ∂haar d

lemma face_memLp (hr : Regular F) (i : Fin 3) :
    MemLp (faceAvg i F) (ENNReal.ofReal 2) (steps 2 d) := by
  let S := ((univ : Corner).erase i).powerset
  have hg : Measurable (fill i (0:Torus d)) :=
    (fill_preserving _).measurable.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (Function.uncurry
      (fun (h : Fin 2 → Torus d) (x : Torus d) => part S F (fill i 0 h) x)) :=
    part_measurable hr.meas _ (hg.comp measurable_fst) measurable_snd
  have ha : StronglyMeasurable (faceAvg i F) := he.stronglyMeasurable.integral_prod_right
  obtain ⟨C,hC⟩ := part_bound hr.bounded S
  refine MemLp.of_bound ha.aestronglyMeasurable C (Eventually.of_forall fun h => ?_)
  have hh := norm_integral_le_of_norm_le_const (μ := haar d)
    (f := fun x => part S F (fill i 0 h) x) (Eventually.of_forall (hC _))
  rw [probReal_univ,mul_one] at hh
  exact hh

lemma filled {k : ℕ} (i : Fin (k+1)) (h : Fin k → Torus d) (t : Torus d) :
    (fun j => Ext.rep (fill i t h j)) =
      Function.update (fun j => Ext.rep (fill i 0 h j)) i (Ext.rep t) := by
  funext j
  by_cases e : j = i
  · subst j
    rw [Function.update_self,fill,Fin.insertNth_apply_same]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
    rw [Function.update_of_ne e]
    simp only [fill,Fin.insertNth_apply_succAbove]

lemma independent_base (h : Mixed B θ F) (i : Fin 3) (u : Fin 2 → Torus d) :
    (∫ t, innerMean F (fill i t u) ∂haar d) =
      faceAvg i F u * conj (faceAvg i (fun w => F (insert i w)) u) := by
  let v := fun j => Ext.rep (fill i 0 u j)
  let P := Gowers.face i F v
  let Q := Gowers.face i (fun w => F (insert i w)) v
  have hg : Measurable (fun z : Torus d × Torus d => fill i z.1 u) :=
    (fill_preserving _).measurable.comp (measurable_fst.prodMk measurable_const)
  have hi : Integrable (Function.uncurry (fun (t x : Torus d) =>
      Gowers.cube F (fun j => Ext.rep (fill i t u j)) (Ext.rep x)))
      ((haar d).prod (haar d)) := part_integrable h.meas h.bounded _ hg measurable_snd
  have he (x t : Torus d) :
      Gowers.cube F (fun j => Ext.rep (fill i t u j)) (Ext.rep x) =
        P (Ext.rep x) * conj (Q (Ext.rep (x+t))) := by
    rw [filled,Gowers.cube_split,((h.insert i).face_periodic i v).add x t]
  unfold innerMean
  rw [integral_integral_swap hi]
  simp only [he,integral_const_mul,integral_conj]
  have ht (x : Torus d) : (∫ t, Q (Ext.rep (x+t)) ∂haar d) =
      ∫ t, Q (Ext.rep t) ∂haar d :=
    integral_add_left_eq_self (fun t => Q (Ext.rep t)) x
  simp only [ht,integral_mul_const]
  rfl

theorem mixed_pair (h : Mixed B θ F) (i : Fin 3) :
    mixedMean F = ∫ u, faceAvg i F u * conj (faceAvg i (fun w => F (insert i w)) u) ∂steps 2 d := by
  rw [mixed_eq h.toRegular,split_last i _ (inner_integrable h.meas h.bounded)]
  exact integral_congr_ae (Eventually.of_forall (independent_base h i))

lemma reflected (h : Mixed B θ F) (i : Fin 3)
    (hc : Gowers.face i (fun w => F (insert i w)) = Gowers.face i F) :
    ‖mixedMean F‖ = ∫ u, ‖faceAvg i F u‖^2 ∂steps 2 d := by
  have he : faceAvg i (fun w => F (insert i w)) = faceAvg i F := by unfold faceAvg; rw [hc]
  rw [mixed_pair h i,he]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.norm_real]
  exact Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))

lemma cs {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) μ) (hg : MemLp g (ENNReal.ofReal 2) μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖^2 ∂μ) * ∫ x, ‖g x‖^2 ∂μ := by
  have h₁ := norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))
  simp only [norm_mul,Complex.norm_conj] at h₁
  have h₂ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h₂
  apply (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem reflect (h : Mixed B θ F) (i : Fin 3) :
    ‖mixedMean F‖^2 ≤ ‖mixedMean (fun w => F (w.erase i))‖ *
      ‖mixedMean (fun w => F (insert i w))‖ := by
  rw [mixed_pair h i,reflected (h.erase i) i
    ((Gowers.face_erase_insert i F).trans (Gowers.face_erase i F).symm),
    reflected (h.insert i) i (by simp only [insert_idem])]
  have he : faceAvg i (fun w => F (w.erase i)) = faceAvg i F := by
    unfold faceAvg
    rw [Gowers.face_erase]
  rw [he]
  exact cs (face_memLp h.toRegular i) (face_memLp (h.insert i).toRegular i)

#print axioms independent_base
#print axioms reflect

end Reflection
end Cyclic.Sharp.Twist
end
