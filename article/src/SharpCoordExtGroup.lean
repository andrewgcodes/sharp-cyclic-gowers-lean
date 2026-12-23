import SharpCoordExtDefs

/-! Kernel, measurable group laws and invariance of the cell-times-count measure. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory
open scoped Matrix ENNReal
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

lemma lift_eq_zero (M : Matrix (Fin m) (Fin d) ℤ) (a : Fin d → ℝ) (k : Z m) :
    lift M (a,k) = 0 ↔ ∃ n : Z d, a = (fun i => (n i : ℝ)) ∧ k = M *ᵥ n := by
  constructor
  · intro he
    refine ⟨floorTuple a,?_,sub_eq_zero.mp (congrArg label he)⟩
    have h : torus a = 0 := congrArg base he
    funext i
    apply sub_eq_zero.mp
    rw [← rep_torus,h,rep_zero]; rfl
  · rintro ⟨n,rfl,rfl⟩
    exact (show lift M ((fun i => (n i:ℝ)),M *ᵥ n) = lift M (0,0) by simpa using lift_shift M 0 0 n).trans (map_zero _)

lemma lift_eq_iff (M : Matrix (Fin m) (Fin d) ℤ) (a b : Fin d → ℝ) (k l : Z m) :
    lift M (a,k) = lift M (b,l) ↔
      ∃ n : Z d, a-b = (fun i => (n i : ℝ)) ∧ k-l = M *ᵥ n := by
  rw [← sub_eq_zero,← map_sub]
  exact lift_eq_zero M (a-b) (k-l)

lemma kernel (M : Matrix (Fin m) (Fin d) ℤ) :
    ((lift M).ker : Set ((Fin d → ℝ) × Z m)) =
      Set.range (fun n : Z d => ((fun i => (n i:ℝ)), M *ᵥ n)) := by
  ext ⟨a,k⟩
  simp only [SetLike.mem_coe,AddMonoidHom.mem_ker,lift_eq_zero,Set.mem_range,Prod.mk.injEq]
  exact exists_congr (fun _ => and_congr eq_comm eq_comm)

def sectionRep (x : Ext M) := (rep x.base,x.label)

@[simp] lemma lift_sectionRep (x : Ext M) : lift M (sectionRep x) = x := lift_rep _ _

lemma section_add (x y : Ext M) :
    sectionRep (x+y) = (sectionRep x + sectionRep y) -
      ((fun i => (carry x.base y.base i:ℝ)),M *ᵥ carry x.base y.base) := by
  apply Prod.ext
  · funext i
    simp only [sectionRep,add_base,Prod.fst_sub,Prod.fst_add,Pi.sub_apply,Pi.add_apply,carry_eq]
    ring
  rfl

@[fun_prop] lemma measurable_torus (d : ℕ) : Measurable (torus (d := d)) :=
  measurable_pi_lambda _ (fun i => (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    (measurable_pi_apply i))
@[fun_prop] lemma measurable_floorTuple (d : ℕ) : Measurable (floorTuple (d := d)) :=
  measurable_pi_lambda _ (fun i => (measurable_pi_apply i).floor)
@[fun_prop] lemma measurable_carry (d : ℕ) :
    Measurable (fun x : Torus d × Torus d => carry x.1 x.2) :=
  (measurable_floorTuple d).comp (((measurable_rep d).comp measurable_fst).add
    ((measurable_rep d).comp measurable_snd))
lemma carry_meas {α : Type*} [MeasurableSpace α] {f g : α → Torus d}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => carry (f x) (g x)) :=
  (measurable_carry d).comp (hf.prodMk hg)
@[fun_prop] lemma measurable_matrix (M : Matrix (Fin m) (Fin d) ℤ) : Measurable M.mulVec :=
  measurable_of_countable _
lemma mk_meas {α : Type*} [MeasurableSpace α] {f : α → Torus d} {g : α → Z m}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => mk M (f x) (g x)) :=
  hf.prodMk hg

@[fun_prop] lemma measurable_lift (M : Matrix (Fin m) (Fin d) ℤ) : Measurable (lift M) := by
  change Measurable (fun x : (Fin d → ℝ) × Z m => mk M (torus x.1)
    (x.2 - M *ᵥ floorTuple x.1))
  exact mk_meas ((measurable_torus d).comp measurable_fst)
    (measurable_snd.sub ((measurable_matrix M).comp ((measurable_floorTuple d).comp measurable_fst)))

@[fun_prop] lemma measurable_sectionRep (M : Matrix (Fin m) (Fin d) ℤ) :
    Measurable (sectionRep (M := M)) :=
  ((measurable_rep d).comp (measurable_base M)).prodMk (measurable_label M)

instance : MeasurableAdd₂ (Ext M) where
  measurable_add := by
    have hb := measurable_base M
    have hl := measurable_label M
    exact mk_meas (M := M) ((hb.comp measurable_fst).add (hb.comp measurable_snd))
      (((hl.comp measurable_fst).add (hl.comp measurable_snd)).sub
        ((measurable_matrix M).comp (carry_meas (hb.comp measurable_fst) (hb.comp measurable_snd))))

instance : MeasurableNeg (Ext M) where
  measurable_neg := by
    have hb := measurable_base M
    exact mk_meas (M := M) hb.neg ((measurable_label M).neg.add
      ((measurable_matrix M).comp (carry_meas hb.neg hb)))

def coords (M : Matrix (Fin m) (Fin d) ℤ) : Ext M ≃ᵐ Torus d × Z m where
  toFun x := (x.base,x.label)
  invFun u := mk M u.1 u.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_base M).prodMk (measurable_label M)
  measurable_invFun := mk_meas measurable_fst measurable_snd

theorem measurePreserving_coords (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving (coords M) (μ M) ((haar d).prod Measure.count) :=
  MeasurePreserving.id _

theorem measurePreserving_mk (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving (fun u : Torus d × Z m => mk M u.1 u.2)
      ((haar d).prod Measure.count) (μ M) := MeasurePreserving.id _

theorem translate (x : Ext M) : MeasurePreserving (fun y : Ext M => x+y) (μ M) (μ M) := by
  let T := fun (b : Torus d) (k : Z m) => x.label + k - M *ᵥ carry x.base b
  have hm : Measurable (Function.uncurry T) := by
    exact (measurable_const.add measurable_snd).sub ((measurable_matrix M).comp
      (carry_meas measurable_const measurable_fst))
  have ht (b : Torus d) : Measure.map (T b) Measure.count = Measure.count := by
    have he : T b = fun k => (x.label - M *ᵥ carry x.base b) + k := by
      funext k; unfold T; abel
    rw [he]
    exact (measurePreserving_add_left Measure.count _).map_eq
  exact (measurePreserving_add_left (haar d) x.base).skew_product hm (Filter.Eventually.of_forall ht)

instance : Measure.IsAddLeftInvariant (μ M) := ⟨fun x => (translate x).map_eq⟩

theorem negate (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving (Neg.neg : Ext M → Ext M) (μ M) (μ M) := by
  let T := fun (b : Torus d) (k : Z m) => -k + M *ᵥ carry (-b) b
  have hm : Measurable (Function.uncurry T) := by
    exact measurable_snd.neg.add ((measurable_matrix M).comp
      (carry_meas measurable_fst.neg measurable_fst))
  have ht (b : Torus d) : Measure.map (T b) Measure.count = Measure.count :=
    ((measurePreserving_add_right Measure.count (M *ᵥ carry (-b) b)).comp
      (Measure.measurePreserving_neg Measure.count)).map_eq
  let : Measure.IsNegInvariant (haar d) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact (Measure.measurePreserving_neg (haar d)).skew_product hm (Filter.Eventually.of_forall ht)

instance : Measure.IsNegInvariant (μ M) := ⟨(negate M).map_eq⟩

#print axioms kernel
#print axioms measurable_lift
#print axioms translate
#print axioms negate
end Cyclic.Sharp.Ext
