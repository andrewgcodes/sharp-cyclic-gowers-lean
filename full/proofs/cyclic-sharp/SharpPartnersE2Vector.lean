import SharpPartnersE2Action

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Lifted.E2
open Coord Vertical
open scoped ComplexConjugate InnerProductSpace

variable {d m s n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
variable {Q : Cover d m → ℂ} {i : Primitive d s} {b : LinearMap.BilinForm ℝ (Vec d)}
variable {τ : Z s →+ Ext.Dual M}

abbrev Space (M : Mat d m) := Lp ℂ 2 (Ext.μ M)

lemma measurable_v (i : Primitive d s) : Measurable (v (m := m) i) :=
  (i.re.continuous_of_finiteDimensional.measurable.comp (Ext.measurable_rep s)).prodMk
    measurable_const

variable (h : Data M P Q) (hg : Gauge M Q (v i) (β i b))
include h hg

omit h hg in
lemma orbit_eq (a : Bundle τ) (x : Ext M) :
    orbit Q i b a x = Gowers.e (-(β i b a.base (Ext.sectionRep x))) * Ext.char a.label x *
      Q (Ext.sectionRep x + v i a.base) := by
  rw [orbit,raw,factor,Ext.lift_sectionRep]
  rfl

omit h in
lemma phase_meas (τ : Z s →+ Ext.Dual M) :
    Measurable (fun q : Bundle τ × Ext M =>
      Gowers.e (-(β i b q.1.base (Ext.sectionRep q.2)))) := by
  have hbase : Measurable (fun q : Bundle τ × Ext M => q.1.base) :=
    (Bundle.measurable_base τ).comp measurable_fst
  have hx : Measurable (fun q : Bundle τ × Ext M => Ext.sectionRep q.2) :=
    (Ext.measurable_sectionRep M).comp measurable_snd
  have he : Measurable (fun q : Bundle τ × Ext M => β i b q.1.base (Ext.sectionRep q.2)) :=
    hg.measurable.comp (hbase.prodMk hx)
  exact measurable_e.comp he.neg

omit h hg in
lemma char_meas (τ : Z s →+ Ext.Dual M) :
    Measurable (fun q : Bundle τ × Ext M => Ext.char q.1.label q.2) :=
  (Ext.measurable_char M).comp (f := fun q : Bundle τ × Ext M => (q.1.label,q.2))
    (((Bundle.measurable_label τ).comp measurable_fst).prodMk measurable_snd)

omit hg in
lemma q_meas (τ : Z s →+ Ext.Dual M) (i : Primitive d s) :
    Measurable (fun q : Bundle τ × Ext M => Q (Ext.sectionRep q.2 + v i q.1.base)) := by
  have hbase : Measurable (fun q : Bundle τ × Ext M => q.1.base) :=
    (Bundle.measurable_base τ).comp measurable_fst
  have hx : Measurable (fun q : Bundle τ × Ext M => Ext.sectionRep q.2) :=
    (Ext.measurable_sectionRep M).comp measurable_snd
  have hv : Measurable (fun q : Bundle τ × Ext M => v (m:=m) i q.1.base) :=
    (measurable_v i).comp hbase
  exact h.meas.comp (hx.add hv)

lemma orbit_meas (τ : Z s →+ Ext.Dual M) :
    Measurable (Function.uncurry (orbit Q i b (τ := τ))) := by
  have he : Function.uncurry (orbit Q i b (τ := τ)) =
      (fun q : Bundle τ × Ext M =>
        Gowers.e (-(β i b q.1.base (Ext.sectionRep q.2))) * Ext.char q.1.label q.2 *
          Q (Ext.sectionRep q.2 + v i q.1.base)) := funext fun q => orbit_eq q.1 q.2
  rw [he]
  exact ((phase_meas hg τ).mul (char_meas τ)).mul (q_meas h τ i)
omit hg in
lemma orbit_norm (b : LinearMap.BilinForm ℝ (Vec d)) (i : Primitive d s)
    (a : Bundle τ) (x : Ext M) :
    ‖orbit Q i b a x‖ = ‖value M Q (x + Ext.lift M (v i a.base))‖ := by
  rw [orbit,raw,norm_mul,factor_norm,one_mul,h.norm_lift,map_add,Ext.lift_sectionRep]
  rfl

lemma orbit_memLp (a : Bundle τ) : MemLp (orbit Q i b a) 2 (Ext.μ M) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((orbit_meas h hg τ).of_uncurry_left (x := a)).aestronglyMeasurable).mpr
  simp only [orbit_norm h]
  exact h.integrable.comp_add_right _

def vector (h : Data M P Q) (hg : Gauge M Q (v i) (β i b)) (a : Bundle τ) : Space M :=
  (orbit_memLp h hg a).toLp _

lemma vector_ae (a : Bundle τ) :
    (fun x => vector h hg a x) =ᵐ[Ext.μ M] orbit Q i b a :=
  (orbit_memLp h hg a).coeFn_toLp

lemma vector_pair (a : Bundle τ) (y : Space M) :
    ⟪vector h hg a,y⟫_ℂ = ∫ x, conj (orbit Q i b a x) * y x ∂Ext.μ M := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vector_ae h hg a] with x hx
  rw [RCLike.inner_apply,hx,mul_comm]

theorem vector_weak (τ : Z s →+ Ext.Dual M) (y : Space M) :
    Measurable (fun a : Bundle τ => ⟪vector h hg a,y⟫_ℂ) := by
  simp only [vector_pair]
  have hm : Measurable (fun q : Bundle τ × Ext M => conj (orbit Q i b q.1 q.2) * y q.2) :=
    (continuous_star.measurable.comp (orbit_meas h hg τ)).mul
      ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma vector_inner (a c : Bundle τ) :
    ⟪vector h hg a,vector h hg c⟫_ℂ =
      ∫ x, conj (orbit Q i b a x) * orbit Q i b c x ∂Ext.μ M := by
  rw [vector_pair]
  exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl (vector_ae h hg c))

theorem vector_overlap (hp : Period M Q i b τ) (a c : Bundle τ) :
    ‖⟪vector h hg a,vector h hg c⟫_ℂ‖^2 = weight M Q i b τ (a-c) := by
  rw [vector_inner,orbit_overlap hg hp]

theorem vector_norm (a : Bundle τ) :
    ‖vector h hg a‖^2 = ∫ x, ‖value M Q x‖^2 ∂Ext.μ M := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_pow]
  apply Eq.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vector h hg a)).symm
  rw [vector_inner]
  simp only [Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal,orbit_norm h]
  rw [integral_add_right_eq_self (fun x => ‖value M Q x‖^2)]

theorem vector_bound (a : Bundle τ) : ‖vector h hg a‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [vector_norm,one_pow]
  exact h.mass

theorem weight_meas (hp : Period M Q i b τ) : Measurable (weight M Q i b τ) := by
  have he (a : Bundle τ) : weight M Q i b τ a =
      ‖⟪vector h hg a,vector h hg (0 : Bundle τ)⟫_ℂ‖^2 := by
    rw [vector_overlap h hg hp,sub_zero]
  rw [funext he]
  exact (vector_weak h hg τ _).norm.pow_const _

theorem weight_bound (hp : Period M Q i b τ) (a : Bundle τ) : weight M Q i b τ a ≤ 1 := by
  have he := vector_overlap h hg hp a 0
  rw [sub_zero] at he
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_one₀ (vector_bound h hg a) (norm_nonneg _) (vector_bound h hg 0))) _).trans_eq
    (one_pow _)

#print axioms vector_weak
#print axioms vector_overlap
#print axioms vector_bound

end Lifted.E2
end Cyclic.Sharp
end
