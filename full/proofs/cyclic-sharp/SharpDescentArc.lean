import SharpDescentRank

/-! A clock circle split into short arcs. Coordinates on the real
cover are chosen in (0,1]. The cylinder leaves every other circle free. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory
set_option autoImplicit false

def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 0 x).val

lemma rep_measurable : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma rep_coe {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) : rep (t : UnitAddCircle) = t := by
  have h : t ∈ Set.Ioc (0:ℝ) (0+1) := by simpa using ht
  rw [rep,AddCircle.equivIoc_coe_eq h]

lemma coe_rep (x : UnitAddCircle) : (rep x : UnitAddCircle) = x :=
  (AddCircle.equivIoc 1 0).symm_apply_apply x

lemma rep_volume {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (AddCircle.haarAddCircle (T := 1)).real (rep ⁻¹' Set.Ioc a b) = b-a := by
  have hm : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have he : (((↑) : ℝ → UnitAddCircle) ⁻¹' (rep ⁻¹' Set.Ioc a b)) ∩ Set.Ioc 0 (0+1) =
      Set.Ioc a b := by
    ext x
    rw [zero_add]
    constructor
    · rintro ⟨h,hx⟩
      simpa only [Set.mem_preimage,rep_coe hx] using h
    · intro h
      have hx : x ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_le_of_lt ha h.1,h.2.trans hb⟩
      exact ⟨by simpa only [Set.mem_preimage,rep_coe hx] using h,hx⟩
  have hs := rep_measurable (measurableSet_Ioc (a := a) (b := b))
  rw [← hm,Measure.real_def,← (UnitAddCircle.measurePreserving_mk 0).measure_preimage
    hs.nullMeasurableSet,Measure.restrict_apply
      ((UnitAddCircle.measurePreserving_mk 0).measurable hs),he,← Measure.real_def,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab)]

variable {r N q u : ℕ} {c e : ℝ}

def cell (r N q : ℕ) (c : ℝ) : Set (Torus (dim r)) :=
  {x | (q:ℝ) < N*rep (x 0) ∧ (N:ℝ)*rep (x 0) ≤ q + c}

lemma cell_eq (r q : ℕ) (c : ℝ) (hN : 0 < N) :
    cell r N q c = Function.eval 0 ⁻¹' (rep ⁻¹' Set.Ioc ((q:ℝ)/N) ((q+c)/N)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  ext x
  change _ ∧ _ ↔ _ < rep (x 0) ∧ rep (x 0) ≤ _
  rw [div_lt_iff₀ hp,le_div_iff₀ hp,mul_comm (rep (x 0))]

lemma cell_meas (r N q : ℕ) (c : ℝ) : MeasurableSet (cell r N q c) := by
  have hm : Measurable (fun x : Torus (dim r) => (N:ℝ)*rep (x 0)) :=
    measurable_const.mul (rep_measurable.comp (measurable_pi_apply _))
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma cell_volume (r : ℕ) (hq : q < N) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (haar (dim r)).real (cell r N q c) = c/N := by
  have hn : 0 < N := by omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu : (q:ℝ)+1 ≤ N := by exact_mod_cast hq
  have he : MeasurePreserving (Function.eval (0 : Fin (dim r))) (haar (dim r))
      AddCircle.haarAddCircle :=
    measurePreserving_eval (fun _ : Fin (dim r) => AddCircle.haarAddCircle (T := 1)) _
  rw [cell_eq _ _ _ hn,Measure.real_def,he.measure_preimage
    (rep_measurable measurableSet_Ioc).nullMeasurableSet,← Measure.real_def,
    rep_volume (by positivity) ((div_le_one hp).mpr (by linarith))
      (div_le_div_of_nonneg_right (by linarith) hp.le)]
  ring

lemma cell_unique {x : Torus (dim r)} (hx : x ∈ cell r N q c)
    (hy : x ∈ cell r N u c) (hc : c ≤ 1) : q = u := by
  have hq : (q:ℝ) < (u:ℝ)+1 := hx.1.trans_le (hy.2.trans (by linarith))
  have hu : (u:ℝ) < (q:ℝ)+1 := hy.1.trans_le (hx.2.trans (by linarith))
  have hq' : q < u+1 := by exact_mod_cast hq
  have hu' : u < q+1 := by exact_mod_cast hu
  omega

lemma cell_add {x y : Torus (dim r)} (hx : x ∈ cell r N q c) (hy : y ∈ cell r N u e)
    (hs : q+u < N) (hc : c+e ≤ 1) : x+y ∈ cell r N (q+u) (c+e) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : (q:ℝ)+u+1 ≤ N := by exact_mod_cast hs
  have h₁ : (q:ℝ)+u < N*(rep (x 0) + rep (y 0)) := by
    rw [mul_add]; exact add_lt_add hx.1 hy.1
  have h₂ : (N:ℝ)*(rep (x 0) + rep (y 0)) ≤ q+u+(c+e) := by
    rw [mul_add]; linarith only [hx.2,hy.2]
  have hr : rep (x 0) + rep (y 0) ∈ Set.Ioc (0:ℝ) 1 := by
    constructor
    · apply pos_of_mul_pos_right _ hp.le
      exact lt_of_le_of_lt (by positivity) h₁
    · apply le_of_mul_le_mul_left _ hp
      linarith only [hh,h₂,hc]
  have he : (x+y) 0 = ((rep (x 0) + rep (y 0) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add,coe_rep,coe_rep]; rfl
  simp only [cell,Set.mem_ofPred_eq,he,rep_coe hr,Nat.cast_add]
  exact ⟨h₁,h₂⟩

#print axioms cell_volume
#print axioms cell_add

end Cyclic.Sharp.Lower
