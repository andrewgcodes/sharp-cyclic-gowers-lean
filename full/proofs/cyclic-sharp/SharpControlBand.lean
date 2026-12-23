import SharpControlAverage

/-! A finite band means finitely many active labels, not absolute
labels on the original cover. The set of allowed frequencies in each
horizontal fibre is an explicit translate of the band. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory Finset Filter
open scoped Classical Matrix ComplexConjugate Topology
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)
  (S : Finset (MidFreq G))

def labels (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ)) (a : Horiz G) :
    Equiv.Perm (MidFreq G) := Equiv.addRight (U.active *ᵥ Ext.floorTuple (U.realEquiv a).1)

lemma active_apply (U : Split (M G χ)) (a : Horiz G) (l : MidFreq G) :
    activeLabel G χ U (a,l) = (labels G χ U a).symm l := by
  rw [activeLabel,U.ext_lift]
  rfl

lemma active_labels (U : Split (M G χ)) (a : Horiz G) (l : MidFreq G) :
    activeLabel G χ U (a,labels G χ U a l) = l := by
  rw [active_apply,Equiv.symm_apply_apply]

lemma labels_shift (U : Split (M G χ)) (a : Horiz G) (l : MidFreq G) (n : Period G) :
    labels G χ U (a+realZ n) l = labels G χ U a l + M G χ *ᵥ n := by
  have he := active_shift U (a,labels G χ U a l) n
  rw [active_labels] at he
  change activeLabel G χ U (a+realZ n,labels G χ U a l + M G χ *ᵥ n) = l at he
  rw [active_apply] at he
  exact (Equiv.eq_symm_apply _).mp he.symm

lemma labels_meas (U : Split (M G χ)) (l : MidFreq G) :
    Measurable (fun a => labels G χ U a l) :=
  measurable_const.add ((Ext.measurable_matrix U.active).comp ((Ext.measurable_floorTuple _).comp
    U.realEquiv.toLinearMap.continuous_of_finiteDimensional.measurable.fst))

lemma trunc_meas : Measurable (p.trunc i S) := by
  have he : p.trunc i S = (activeLabel G χ U ⁻¹' (S : Set (MidFreq G))).indicator (p.projected i) := by
    funext x; simp [trunc,Set.indicator]
  rw [he]
  exact (p.projected_meas i).indicator (active_meas U S.measurableSet)

lemma trunc_le (x : Cover G) : ‖p.trunc i S x‖ ≤ ‖p.projected i x‖ := by
  unfold trunc
  split
  · exact le_rfl
  rw [norm_zero];exact norm_nonneg _

lemma trunc_bound (hf : ∀ x, ‖f x‖ ≤ 1) (x : Cover G) : ‖p.trunc i S x‖ ≤ 1 :=
  (p.trunc_le i S x).trans (p.projected_bound i hf x)

lemma trunc_on (a : Horiz G) {l : MidFreq G} (hl : l ∈ S) :
    p.trunc i S (a,labels G χ U a l) = p.projected i (a,labels G χ U a l) := by
  rw [trunc,active_labels,if_pos hl]

def indices (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
    (a : Horiz G) (S : Finset (MidFreq G)) :=
  S.map (labels G χ U a).toEmbedding

lemma trunc_off (a : Horiz G) {l : MidFreq G} (hl : l ∉ indices G χ U a S) :
    p.trunc i S (a,l) = 0 := by
  rw [trunc,active_apply,if_neg]
  exact fun he => hl (mem_map.mpr ⟨_,he,(labels G χ U a).apply_symm_apply _⟩)

abbrev val (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (S : Finset (MidFreq G)) (x : Extension G χ) := p.trunc i S (Ext.sectionRep x)

lemma val_meas : Measurable (p.val i S) := (p.trunc_meas i S).comp (Ext.measurable_sectionRep _)

lemma val_int (hf : ∀ x, ‖f x‖ ≤ 1) : Integrable (p.val i S) (Ext.μ (M G χ)) := by
  let A := fun a => indices G χ U (Ext.rep a) S
  let v := fun z : Torus (count G 1) × MidFreq G => p.trunc i S (Ext.rep z.1,z.2)
  have hm : Measurable v := p.val_meas i S
  have hz (a) : ∀ l ∉ A a, ‖v (a,l)‖ = 0 := by
    intro l hl
    change ‖p.trunc i S (Ext.rep a,l)‖ = 0
    rw [p.trunc_off i S _ hl,norm_zero]
  have hh (a) : Integrable (fun l => v (a,l)) Measure.count :=
    integrable_count_iff.mpr (hasSum_sum_of_ne_finset_zero (hz a)).summable
  change Integrable v ((haar _).prod Measure.count)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hh,?_⟩
  refine Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    S.card (Eventually.of_forall fun a => ?_)
  have he := integral_countable (hh a).norm
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] at he
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),he,tsum_eq_sum (hz a)]
  apply le_trans (sum_le_card_nsmul (A a) _ 1 (fun _ _ => p.trunc_bound i S hf _))
  simp [A,indices]

def bandEnergy := ∫ x, ‖p.val i S x‖^2 ∂Ext.μ (M G χ)

lemma trunc_half {η : ℝ} (hη : 0 < η) (he : η ≤ p.projectedEnergy i) :
    ∃ S, η/2 ≤ p.bandEnergy i S := by
  let v := fun x : Extension G χ => ‖p.projected i (Ext.sectionRep x)‖^2
  have hv : Integrable v (Ext.μ (M G χ)) := by
    by_contra hn
    exact (hη.not_ge (he.trans_eq (integral_undef hn)))
  let F := fun (s : Finset (MidFreq G)) (x : Extension G χ) => ‖p.val i s x‖^2
  have ht : Tendsto (fun s => p.bandEnergy i s) atTop (𝓝 (p.projectedEnergy i)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) v
      (Eventually.of_forall fun s => ((p.val_meas i s).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_) hv
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (p.trunc_le i s _) _
    apply tendsto_const_nhds.congr'
    let l := activeLabel G χ U (Ext.sectionRep x)
    filter_upwards [eventually_ge_atTop ({l} : Finset (MidFreq G))] with s hs
    have hl : l ∈ s := hs (mem_singleton_self _)
    unfold l at hl
    simp only [F,val,trunc,if_pos hl]
  obtain ⟨s,hs⟩ := (ht.eventually (lt_mem_nhds ((half_lt_self hη).trans_le he))).exists
  exact ⟨s,hs.le⟩

#print axioms val_int
#print axioms trunc_half
end Cyclic.Sharp.Vertical.Packet
