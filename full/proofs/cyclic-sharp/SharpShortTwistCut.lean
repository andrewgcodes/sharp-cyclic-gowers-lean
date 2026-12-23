import SharpShortTwistDefs

/-! Finite-label exhaustion followed by a single active-coordinate box.
The number of boxes depends only on the active dimension. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m n r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
    {D : Set (Ext M)} {f : Ext M → ℂ}

lemma cut_labels (hD : MeasurableSet D) (hv : eps n ≤ (Ext.μ M).real D) :
    ∃ A ⊆ D, MeasurableSet A ∧ (Ext.label '' A).Finite ∧ eps (n+1) ≤ (Ext.μ M).real A := by
  let E := fun S : Finset (Z m) => {x | x ∈ D ∧ x.label ∈ S}
  have he : Monotone E := fun _ _ h _ hx => ⟨hx.1,h hx.2⟩
  have hu : (⋃ S, E S) = D := by
    ext x
    exact ⟨fun h => by obtain ⟨S,hx⟩ := Set.mem_iUnion.mp h; exact hx.1,
      fun h => Set.mem_iUnion.mpr ⟨{x.label},h,mem_singleton_self _⟩⟩
  have hfin : Ext.μ M D ≠ ∞ := by
    intro h
    rw [Measure.real_def,h,ENNReal.toReal_top] at hv
    exact (eps_positive _).not_ge hv
  have hlt : ENNReal.ofReal (eps (n+1)) < Ext.μ M D := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal (eps_positive _).le hfin).mpr
    exact (show eps (n+1) < eps n by linarith only [Star.half_next n,eps_positive (n+1)]).trans_le hv
  have hsup := he.measure_iUnion (μ := Ext.μ M)
  rw [hu] at hsup
  rw [hsup,lt_iSup_iff] at hlt
  obtain ⟨S,hS⟩ := hlt
  have hsub : E S ⊆ D := fun _ h => h.1
  refine ⟨E S,hsub,hD.inter ((Ext.measurable_label M) S.measurableSet),?_,?_⟩
  · exact S.finite_toSet.subset (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
  · exact ((ENNReal.ofReal_lt_iff_lt_toReal (eps_positive _).le (ne_top_of_le_ne_top hfin
      (measure_mono hsub))).mp hS).le

def digit (x : ℝ) : Fin 16 := ⟨⌊16*x⌋₊ % 16,Nat.mod_lt _ (by decide)⟩

lemma digit_width {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (he : digit x = digit y) : |x-y| ≤ 1/10 := by
  have h (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ((digit t).val:ℝ) ≤ 16*t ∧ 16*t < (digit t).val + (1:ℝ) := by
    have ht₀ : 0 ≤ 16*t := by linarith [ht.1]
    have hu : ⌊16*t⌋₊ < 16 := (Nat.floor_lt ht₀).mpr (by norm_num; linarith [ht.2])
    simp only [digit,Nat.mod_eq_of_lt hu]
    exact ⟨Nat.floor_le ht₀,Nat.lt_floor_add_one _⟩
  have h₁ := h x hx
  rw [he] at h₁
  have h₂ := h y hy
  rw [abs_le]
  constructor <;> linarith

def boxIndex (r : ℕ) (x : Ext M) (i : Fin r) : Fin 16 :=
  if h : i.val < d then digit (Ext.rep x.base ⟨i.val,h⟩) else 0

lemma box_measurable (M : Matrix (Fin m) (Fin d) ℤ) (r : ℕ) :
    Measurable (boxIndex (M := M) r) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i.val < d
  · simp only [boxIndex,dif_pos hi]
    let f : ℕ → Fin 16 := fun j => ⟨j%16,Nat.mod_lt _ (by decide)⟩
    exact (measurable_of_countable f).comp
      (Measurable.nat_floor (measurable_const.mul ((measurable_pi_apply _).comp
        ((Ext.measurable_rep d).comp (Ext.measurable_base M)))))
  · simp only [boxIndex,dif_neg hi]
    exact measurable_const

lemma box_narrow (b : Fin r → Fin 16) :
    Narrow {x | x ∈ D ∧ boxIndex r x = b} r := by
  intro x hx y hy i hi
  apply digit_width (Ext.rep_range _ _) (Ext.rep_range _ _)
  have he := congrFun (hx.2.trans hy.2.symm) ⟨i.val,hi⟩
  simpa only [boxIndex,dif_pos i.isLt,Fin.eta] using he

lemma cut_box (hD : MeasurableSet D) (hv : eps n ≤ (Ext.μ M).real D) (r : ℕ) :
    ∃ A ⊆ D, MeasurableSet A ∧ Narrow A r ∧ eps (n+4*r) ≤ (Ext.μ M).real A := by
  let E := fun b : Fin r → Fin 16 => {x | x ∈ D ∧ boxIndex r x = b}
  have hu : (⋃ b, E b) = D := by
    ext x
    exact ⟨fun h => by obtain ⟨b,hx⟩ := Set.mem_iUnion.mp h; exact hx.1,
      fun h => Set.mem_iUnion.mpr ⟨_,h,rfl⟩⟩
  have hm := measureReal_iUnion_fintype_le (μ := Ext.μ M) E
  rw [hu] at hm
  have hsum : (∑ _b : Fin r → Fin 16, eps (n+4*r)) = eps n := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,Star.eps_product,eps,eps,pow_mul]
    norm_num
    field_simp
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty (hsum.le.trans (hv.trans hm))
  exact ⟨E b,fun _ h => h.1,hD.inter ((box_measurable M r) (measurableSet_singleton b)),
    box_narrow _,hb⟩

lemma cut_size (hl : (Ext.label '' D).Finite)
    (hs : ∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2))
    (ht : ∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1)
    (hu : ∀ x ∈ D, eps n ≤ ‖f x‖) : Size (n*2) D := by
  intro a
  let S := hl.toFinset.filter fun l => Ext.mk M a l ∈ D
  have h : Supported D hl.toFinset := fun x hx => hl.mem_toFinset.mpr ⟨x,hx,rfl⟩
  rw [labelSet h,Set.ncard_coe_finset]
  have h₁ : (∑ _l ∈ S, eps n ^ 2) ≤ 1 := by
    apply le_trans _ (((hs a).sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (ht a))
    exact sum_le_sum fun l h => pow_le_pow_left₀ (eps_positive _).le (hu _ (mem_filter.mp h).2) _
  rw [sum_const,nsmul_eq_mul,← Star.eps_multiple,eps,mul_one_div,
    div_le_iff₀ (by positivity),one_mul] at h₁
  exact_mod_cast h₁

#print axioms cut_labels
#print axioms cut_box
#print axioms cut_size
end Cyclic.Sharp.Thick
end
