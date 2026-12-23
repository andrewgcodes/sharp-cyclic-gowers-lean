import SharpCoordExtGroup
import SharpCoordHaarDefs

/-! Unit-cell representatives and integration of functions periodic along
the graph of the integer matrix. The measure of the label axis is counting. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory Coord
open scoped Matrix ENNReal
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

lemma rep_mem (x : Torus d) : rep x ∈ cell d := (cell_mem _).mpr (rep_range x)

lemma rep_torus_of_mem {a : Vec d} (ha : a ∈ cell d) : rep (torus a) = a := by
  ext i
  have hi : ⌊a i⌋ = 0 := Int.floor_eq_zero_iff.mpr ((cell_mem _).mp ha i)
  rw [rep_torus,floorTuple,hi,Int.cast_zero,sub_zero]

lemma measEmb_rep (d : ℕ) : MeasurableEmbedding (rep (d := d)) := by
  have he : Set.range (rep (d := d)) = cell d := by
    ext a
    exact ⟨by rintro ⟨x,rfl⟩; exact rep_mem x,fun h => ⟨_,rep_torus_of_mem h⟩⟩
  exact MeasurableEmbedding.of_measurable_inverse (measurable_rep _) (he ▸ measurableSet_cell d)
    (measurable_torus d) torus_rep

theorem measurePreserving_torus (d : ℕ) : MeasurePreserving torus (cellMeasure d) (haar d) := by
  have h : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ico (0:ℝ) 1)) AddCircle.haarAddCircle := by
    have hm : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hm,Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using! UnitAddCircle.measurePreserving_mk 0
  rw [cellMeasure_eq]
  exact measurePreserving_pi _ _ (fun i : Fin d => h)

theorem measurePreserving_rep (d : ℕ) : MeasurePreserving rep (haar d) (cellMeasure d) := by
  refine ⟨measurable_rep d,?_⟩
  rw [← (measurePreserving_torus d).map_eq,Measure.map_map (measurable_rep d) (measurable_torus d)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (ae_restrict_mem (measurableSet_cell d)).mono fun _ h => rep_torus_of_mem h

theorem measurePreserving_sectionRep (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving sectionRep (μ M) ((cellMeasure d).prod (Measure.count (α := Z m))) :=
  ((measurePreserving_rep d).prod (MeasurePreserving.id Measure.count)).comp
    (measurePreserving_coords M)

lemma measEmb_sectionRep (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurableEmbedding (sectionRep (M := M)) := by
  have he : Set.range (sectionRep (M := M)) = cell d ×ˢ (Set.univ : Set (Z m)) := by
    ext ⟨a,k⟩
    constructor
    · rintro ⟨x,e⟩
      rw [← e]
      exact ⟨rep_mem _,Set.mem_univ _⟩
    intro h
    exact ⟨mk M (torus a) k,Prod.ext (rep_torus_of_mem h.1) rfl⟩
  exact MeasurableEmbedding.of_measurable_inverse (measurable_sectionRep M)
    (by rw [he]; exact (measurableSet_cell _).prod MeasurableSet.univ) (measurable_lift M)
    lift_sectionRep

theorem measurePreserving_lift (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving (lift M) ((cellMeasure d).prod Measure.count) (μ M) := by
  refine ⟨measurable_lift M,?_⟩
  rw [← (measurePreserving_sectionRep M).map_eq,
    Measure.map_map (measurable_lift M) (measurable_sectionRep M)]
  exact (Measure.map_congr (Filter.Eventually.of_forall (fun x => lift_sectionRep x))).trans
    Measure.map_id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_rep (F : Vec d → E) :
    (∫ x, F (rep x) ∂haar d) = ∫ a in cell d, F a :=
  (measurePreserving_rep d).integral_comp (measEmb_rep d) F

theorem integral_torus (F : Torus d → E) :
    (∫ a in cell d, F (torus a)) = ∫ x, F x ∂haar d := by
  rw [← integral_rep (fun a => F (torus a))]
  simp only [torus_rep]

theorem integral_sectionRep (M : Matrix (Fin m) (Fin d) ℤ) (F : Vec d × Z m → E) :
    (∫ x, F (sectionRep x) ∂μ M) = ∫ u, F u ∂(cellMeasure d).prod Measure.count :=
  (measurePreserving_sectionRep M).integral_comp (measEmb_sectionRep M) F

theorem integral_lift (F : Ext M → E) :
    (∫ u, F (lift M u) ∂(cellMeasure d).prod Measure.count) = ∫ x, F x ∂μ M := by
  rw [← integral_sectionRep M (fun u => F (lift M u))]
  simp only [lift_sectionRep]

theorem integral_mk (F : Ext M → E) (hF : Integrable F (μ M)) :
    (∫ x, F x ∂μ M) = ∫ b, ∫ k, F (mk M b k) ∂Measure.count ∂haar d :=
  integral_prod (fun x : Torus d × Z m => F (mk M x.1 x.2)) hF

theorem lintegral_mk (F : Ext M → ℝ≥0∞) (hF : AEMeasurable F (μ M)) :
    (∫⁻ x, F x ∂μ M) = ∫⁻ b, ∑' k, F (mk M b k) ∂haar d := by
  have h := lintegral_prod (μ := haar d) (ν := Measure.count)
    (fun x : Torus d × Z m => F (mk M x.1 x.2)) hF
  simp only [lintegral_count] at h
  exact h

theorem integral_sum [CompleteSpace E] (F : Ext M → E) (hF : Integrable F (μ M)) :
    (∫ x, F x ∂μ M) = ∫ b, ∑' k, F (mk M b k) ∂haar d := by
  rw [integral_mk F hF]
  have he : Integrable (fun x : Torus d × Z m => F (mk M x.1 x.2)) ((haar d).prod Measure.count) :=
    hF
  apply integral_congr_ae
  filter_upwards [he.prod_right_ae] with b hb
  rw [integral_countable hb]
  simp [Measure.real_def]

def Periodic (M : Matrix (Fin m) (Fin d) ℤ) {W : Type*} (F : Vec d × Z m → W) :=
  ∀ (a : Vec d) (k : Z m) (n : Z d),
    F (a+(fun i => (n i:ℝ)),k+M *ᵥ n) = F (a,k)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Periodic.section_lift {F : Vec d × Z m → E} (h : Periodic M F) (u : Vec d × Z m) :
    F (sectionRep (lift M u)) = F u := by
  rcases u with ⟨a,k⟩
  have he : a = rep (torus a) + (fun i => (floorTuple a i:ℝ)) := by
    ext i; simp only [Pi.add_apply,rep_torus,sub_add_cancel]
  have hh := h (rep (torus a)) (k - M *ᵥ floorTuple a) (floorTuple a)
  rw [← he,sub_add_cancel] at hh
  exact hh.symm

theorem Periodic.integral_translate {F : Vec d × Z m → E} (h : Periodic M F)
    (v : Vec d × Z m) :
    (∫ u, F (v+u) ∂(cellMeasure d).prod Measure.count) =
      ∫ u, F u ∂(cellMeasure d).prod Measure.count := by
  rw [← integral_sectionRep M (fun u => F (v+u)),← integral_sectionRep M F]
  have he (x : Ext M) : F (v+sectionRep x) = F (sectionRep (lift M v + x)) := by
    have h' := h.section_lift (v+sectionRep x)
    rw [map_add,lift_sectionRep] at h'
    exact h'.symm
  simp only [he]
  exact integral_add_left_eq_self (fun x => F (sectionRep x)) (lift M v)

#print axioms measurePreserving_rep
#print axioms measurePreserving_lift
#print axioms integral_sum
#print axioms Periodic.integral_translate
end Cyclic.Sharp.Ext
