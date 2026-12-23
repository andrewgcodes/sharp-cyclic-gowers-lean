import SharpShortThickSignal

/-! Each discrete lift of an internal cube injects into a distinct
contribution of one in the frequency expansion. All other contributions
are nonnegative after integrating over the auxiliary torus. -/

noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    {S : Finset (Z m)}

def good (D : Set (Ext M)) (x : CubeArgs 3 d) (l : Vtx → Z m) : Prop :=
  ∀ w, Ext.mk M (Gowers.vertex x.1 x.2 w) (l w) ∈ D

def term (D : Set (Ext M)) (x : CubeArgs 3 d) (l : Vtx → Z m) (y : CubeArgs 3 m) : ℂ :=
  if good D x l then mode l y else 0

lemma term_integrable (D : Set (Ext M)) (x : CubeArgs 3 d) (l : Vtx → Z m) :
    Integrable (term D x l) (cubeMeasure 3 m) := by
  by_cases h : good D x l
  · unfold term; simp only [if_pos h]; exact mode_integrable l
  · unfold term; simp only [if_neg h]; exact integrable_zero _ _ _

lemma term_nonneg (D : Set (Ext M)) (x : CubeArgs 3 d) (l : Vtx → Z m) :
    0 ≤ (∫ y, term D x l y ∂cubeMeasure 3 m).re := by
  by_cases h : good D x l
  · rcases mode_integral l with hv|hv <;> simp only [term,if_pos h,hv] <;> norm_num
  · simp [term,h]

lemma term_prod (D : Set (Ext M)) (x : CubeArgs 3 d) (l : Vtx → Z m) (y : CubeArgs 3 m) :
    (∏ w : Vtx, Gowers.twist w.card (if Ext.mk M (Gowers.vertex x.1 x.2 w) (l w) ∈ D
      then mFourier (l w) (Gowers.vertex y.1 y.2 w) else 0)) = term D x l y := by
  rw [term]
  split
  next h => simp only [if_pos (h _),mode]
  next h =>
    unfold good at h
    push Not at h
    obtain ⟨w,hw⟩ := h
    exact prod_eq_zero (mem_univ w) (by rw [if_neg hw,Gowers.twist_zero])

lemma expand_signal (D : Set (Ext M)) (S : Finset (Z m)) (x : CubeArgs 3 d) (y : CubeArgs 3 m) :
    cubeFn 3 (signal D S) (combine (pair d m) (x,y)) =
      ∑ l : Vtx → S, term D x (fun w => (l w).val) y := by
  simp only [cubeFn,Gowers.cube,signal,pair_vertex,fst_pair,snd_pair,Gowers.twist_sum]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun l _ => term_prod D x (fun w => (l w).val) y

def assignment (h : Supported D S) (x : CubeArgs 3 d) (u : sectionSet D x) (w : Vtx) : S :=
  ⟨(Gowers.vertex (params M (x,u.val)).1 (params M (x,u.val)).2 w).label,h _ (u.property w)⟩

lemma assignment_injective (h : Supported D S) (x : CubeArgs 3 d) :
    Function.Injective (assignment h x) := by
  intro u v he
  let q := params M (x,u.val)
  let t := params M (x,v.val)
  have hh (w : Vtx) : Gowers.vertex q.1 q.2 w = Gowers.vertex t.1 t.2 w := by
    apply Ext.ext
    · rw [base_vertex,base_vertex]
      rfl
    · exact congrArg (fun a : S => a.val) (congrFun he w)
  have hb : q.2 = t.2 := by simpa only [Gowers.vertex_empty] using hh ∅
  have ha (i : Fin 3) : q.1 i = t.1 i := by
    have hc := hh {i}
    rw [Gowers.vertex_singleton,Gowers.vertex_singleton,hb] at hc
    exact add_left_cancel hc
  apply Subtype.ext
  exact Prod.ext (funext fun i => congrArg Ext.label (ha i)) (congrArg Ext.label hb)

lemma assignment_good (h : Supported D S) (x : CubeArgs 3 d) (u : sectionSet D x) :
    good D x (fun w => (assignment h x u w).val) := by
  intro w
  let q := params M (x,u.val)
  have hb : (Gowers.vertex q.1 q.2 w).base = Gowers.vertex x.1 x.2 w := base_vertex _ w
  rw [← hb]
  exact u.property w

lemma assignment_one (h : Supported D S) (hw : NoWrap D)
    (x : CubeArgs 3 d) (u : sectionSet D x) :
    (∫ y, term D x (fun w => (assignment h x u w).val) y ∂cubeMeasure 3 m).re = 1 := by
  have ha : Gowers.Affine (fun w => (assignment h x u w).val) := label_affine hw _ u.property
  simp only [term,if_pos (assignment_good h x u),affine_mode ha,integral_const,probReal_univ,
    one_smul,Complex.one_re]

theorem vertical_lower (h : Supported D S) (hw : NoWrap D) (x : CubeArgs 3 d) :
    Measure.count.real (sectionSet D x) ≤
      (∫ y, cubeFn 3 (signal D S) (combine (pair d m) (x,y)) ∂cubeMeasure 3 m).re := by
  have inj := assignment_injective h x
  have : Finite (sectionSet D x) := Finite.of_injective _ inj
  let := Fintype.ofFinite (sectionSet D x)
  let e : sectionSet D x ↪ (Vtx → S) := ⟨_,inj⟩
  simp_rw [expand_signal]
  rw [integral_finsetSum _ (fun l _ => term_integrable D x (fun w => (l w).val)),Complex.re_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (univ.map e))
    (fun i _ _ => term_nonneg _ _ _))
  rw [Finset.sum_map]
  have he (u) : (∫ y, term D x (fun w => (e u w).val) y ∂cubeMeasure 3 m).re = 1 :=
    assignment_one h hw x u
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hs : (sectionSet D x).Finite := Set.finite_coe_iff.mp inferInstance
  rw [Measure.real_def,Measure.count_apply_finite _ hs,ENNReal.toReal_natCast]
  rw [← Set.ncard_eq_toFinset_card (sectionSet D x) hs,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

#print axioms expand_signal
#print axioms assignment_injective
#print axioms vertical_lower
end Cyclic.Sharp.Thick
end
