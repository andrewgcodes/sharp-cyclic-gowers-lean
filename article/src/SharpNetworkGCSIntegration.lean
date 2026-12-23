import SharpNetworkGCSDefs

/-! Integrate bounded sections over the coordinate directions of Haar cubes,
without continuity hypotheses at the edges of the fundamental cells. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

namespace Reflection
variable {k : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {F : Finset (Fin k) → Vec d → ℂ}

def part (S : Finset (Finset (Fin k))) (F : Finset (Fin k) → Vec d → ℂ)
    (h : Fin k → Torus d) (x : Torus d) : ℂ :=
  ∏ w ∈ S, Gowers.twist w.card (F w (Gowers.vertex (fun i => Ext.rep (h i)) (Ext.rep x) w))

lemma part_measurable (hm : ∀ w, Measurable (F w)) (S : Finset (Finset (Fin k)))
    {g : X → Fin k → Torus d} (hg : Measurable g) {x : X → Torus d} (hx : Measurable x) :
    Measurable (fun z => part S F (g z) (x z)) := by
  unfold part
  apply Finset.measurable_prod
  intro w _
  have hv : Measurable (fun z => Gowers.vertex (fun i => Ext.rep (g z i)) (Ext.rep (x z)) w) := by
    unfold Gowers.vertex
    exact ((Ext.measurable_rep _).comp hx).add (Finset.measurable_sum _ fun i _ =>
      (Ext.measurable_rep _).comp ((measurable_pi_apply i).comp hg))
  unfold Gowers.twist
  split
  · exact (hm w).comp hv
  · exact Complex.continuous_conj.measurable.comp ((hm w).comp hv)

lemma part_bound (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C)
    (S : Finset (Finset (Fin k))) :
    ∃ C : ℝ, ∀ h x, ‖part S F h x‖ ≤ C := by
  choose c hc using hb
  refine ⟨∏ w ∈ S, c w,?_⟩
  intro h x
  rw [part,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun w _ => by rw [Gowers.norm_twist]; exact hc w _)

lemma part_integrable {μ : Measure X} [IsFiniteMeasure μ]
    (hm : ∀ w, Measurable (F w)) (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C)
    (S : Finset (Finset (Fin k))) {g : X → Fin k → Torus d} (hg : Measurable g)
    {x : X → Torus d} (hx : Measurable x) :
    Integrable (fun z => part S F (g z) (x z)) μ := by
  obtain ⟨C,h⟩ := part_bound hb S
  exact Integrable.of_bound (part_measurable hm S hg hx).aestronglyMeasurable C
    (Eventually.of_forall fun _ => h _ _)

def innerMean (F : Finset (Fin k) → Vec d → ℂ) (h : Fin k → Torus d) : ℂ :=
  ∫ x, Gowers.cube F (fun i => Ext.rep (h i)) (Ext.rep x) ∂haar d

lemma inner_integrable (hm : ∀ w, Measurable (F w))
    (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    Integrable (innerMean F) (steps k d) := by
  have hi : Integrable (fun z : (Fin k → Torus d) × Torus d => part univ F z.1 z.2)
      ((steps k d).prod (haar d)) := part_integrable hm hb _ measurable_fst measurable_snd
  exact hi.integral_prod_left

def fill (i : Fin (k+1)) (t : Torus d) (h : Fin k → Torus d) : Fin (k+1) → Torus d :=
  i.insertNth (α := fun _ => Torus d) t h

lemma fill_preserving (i : Fin (k+1)) :
    MeasurePreserving (fun z : Torus d × (Fin k → Torus d) => fill i z.1 z.2)
      ((haar d).prod (steps k d)) (steps (k+1) d) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => haar d) i).symm _

lemma split_first (i : Fin (k+1)) (f : (Fin (k+1) → Torus d) → ℂ)
    (hf : Integrable f (steps (k+1) d)) :
    (∫ h, f h ∂steps (k+1) d) =
      ∫ t, ∫ h, f (fill i t h) ∂steps k d ∂haar d := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Torus d) i
  have he : MeasurePreserving e.symm ((haar d).prod (steps k d)) (steps (k+1) d) :=
    fill_preserving _
  rw [← he.integral_comp' f]
  exact integral_prod _ ((he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)

lemma split_last (i : Fin (k+1)) (f : (Fin (k+1) → Torus d) → ℂ)
    (hf : Integrable f (steps (k+1) d)) :
    (∫ h, f h ∂steps (k+1) d) =
      ∫ h, ∫ t, f (fill i t h) ∂haar d ∂steps k d := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Torus d) i
  have he : MeasurePreserving e.symm ((haar d).prod (steps k d)) (steps (k+1) d) :=
    fill_preserving _
  rw [← he.integral_comp' f]
  exact integral_prod_symm _ ((he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)

variable {F : Family d} {θ : Phases d}

lemma integral_two (f : (Fin 2 → Torus d) → ℂ) (hf : Integrable f (steps 2 d)) :
    (∫ h, f h ∂steps 2 d) = ∫ a, ∫ b, f ![a,b] ∂haar d ∂haar d := by
  let e := MeasurableEquiv.finTwoArrow (α := Torus d)
  have he : MeasurePreserving e.symm ((haar d).prod (haar d)) (steps 2 d) :=
    (measurePreserving_finTwoArrow (haar d)).symm _
  rw [← he.integral_comp' f]
  have hi := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun a => integral_congr_ae (Eventually.of_forall fun b => ?_)
  exact congrArg f (show e.symm (a,b) = ![a,b] by funext i; fin_cases i <;> rfl)

lemma mixed_eq (hr : Regular F) :
    mixedMean F = ∫ h, innerMean F h ∂steps 3 d := by
  rw [split_first (0:Fin 3) _ (inner_integrable hr.meas hr.bounded)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hg : Measurable (fill (0:Fin 3) t) :=
    (fill_preserving _).measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun h => innerMean F (fill 0 t h)) (steps 2 d) := by
    have hh : Integrable (fun z : (Fin 2 → Torus d) × Torus d =>
        part univ F (fill 0 t z.1) z.2) ((steps 2 d).prod (haar d)) :=
      part_integrable hr.meas hr.bounded _ (hg.comp measurable_fst) measurable_snd
    exact hh.integral_prod_left
  dsimp only
  rw [integral_two _ hi]
  refine integral_congr_ae (Eventually.of_forall fun a =>
    integral_congr_ae (Eventually.of_forall fun b => ?_))
  have he : (fun i => Ext.rep (fill (0:Fin 3) t ![a,b] i)) =
      ![Ext.rep t,Ext.rep a,Ext.rep b] := by
    funext i
    fin_cases i <;> rfl
  dsimp only [innerMean]
  rw [he]

#print axioms mixed_eq

end Reflection
end Cyclic.Sharp.Twist
end
