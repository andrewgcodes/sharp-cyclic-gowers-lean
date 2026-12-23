import OrdersMetricWordTriples
import OrdersRectifyLong

/-! Remove short periods for an arbitrary additive
map from a finite-dimensional real space. A new direction
increases the covering radius by at most the cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Module Submodule
open NearFour (Vec)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup G] {π : E →+ G} {R : ℝ} {W : Submodule ℝ E}

section
private def Covered (π : E →+ G) (R : ℝ) (W : Submodule ℝ E) : Prop :=
  ∀ w ∈ W, ∃ z, π z = 0 ∧ ‖w-z‖ ≤ finrank ℝ W * R

private lemma Covered.grow (h : Covered π R W) (hR : 0 ≤ R)
    {z : E} (hz : π z = 0) {w : E} (hw : w ∈ W)
    (hd : ‖z-w‖ ≤ R) (hne : z ∉ W) : Covered π R (W ⊔ ℝ ∙ z) := by
  have ht : W < W ⊔ ℝ ∙ z := lt_of_le_of_ne le_sup_left (fun he =>
    hne (he.symm ▸ (show z ∈ W ⊔ ℝ ∙ z from (show ℝ ∙ z ≤ W ⊔ ℝ ∙ z from le_sup_right) (mem_span_singleton_self z))))
  have hr : (finrank ℝ W:ℝ)+1 ≤ finrank ℝ (↥(W ⊔ ℝ ∙ z)) := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt ht
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  let t := Int.fract c
  have ht' : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg c)]
    exact (Int.fract_lt_one c).le
  obtain ⟨v,hv,hb⟩ := h _ (W.add_mem ha (W.smul_mem t hw))
  refine ⟨v + (⌊c⌋:ℝ) • z,by rw [map_add,hv,Int.cast_smul_eq_zsmul,map_zsmul,hz,smul_zero,zero_add],?_⟩
  have he : a + c • z - (v + (⌊c⌋:ℝ) • z) = a + t • w - v + t • (z-w) := by
    unfold t Int.fract
    module
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hb ((norm_smul_le _ _).trans
    ((mul_le_mul ht' hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))).trans ?_)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hr hR

theorem period_gap (π : E →+ G) (hR : 0 ≤ R) : ∃ W : Submodule ℝ E,
    (∀ x ∈ W, ∃ z, π z = 0 ∧ ‖x-z‖ ≤ finrank ℝ E * R) ∧
    ∀ z, π z = 0 → ∀ w ∈ W, ‖z-w‖ ≤ R → z ∈ W := by
  let S := (Finset.range (finrank ℝ E + 1)).filter
    (fun n => ∃ W, Covered π R W ∧ finrank ℝ W = n)
  have hmax (W : Submodule ℝ (E)) : finrank ℝ W ≤ finrank ℝ E := Submodule.finrank_le W
  have mem (W : Submodule ℝ (E)) (hw : Covered π R W) : finrank ℝ W ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax W)),W,hw,rfl⟩
  have hb : Covered π R ⊥ := by
    intro x hx
    rw [show x = 0 from hx]
    exact ⟨0,map_zero _,by simp⟩
  have hn : S.Nonempty := ⟨_,mem _ hb⟩
  obtain ⟨W,hw,he⟩ := (Finset.mem_filter.mp (S.max'_mem hn)).2
  refine ⟨W,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hd⟩ := hw x hx
    exact ⟨z,hz,hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax _)) hR)⟩
  intro z hz w hw' hd
  by_contra hne
  have ht : W < W ⊔ ℝ ∙ z := lt_of_le_of_ne le_sup_left (fun h =>
    hne (h.symm ▸ (show z ∈ W ⊔ ℝ ∙ z from (show ℝ ∙ z ≤ W ⊔ ℝ ∙ z from le_sup_right) (mem_span_singleton_self z))))
  have hh := Finset.le_max' S _ (mem _ (hw.grow hR hz hw' hd hne))
  exact (Submodule.finrank_lt_finrank_of_lt ht).not_ge (hh.trans_eq he.symm)

#print axioms period_gap
end

/-! In the quotient every short period lies in a real
subspace killed by the error map. Returning to the original
group costs one additive error independent of the word length. -/
section
theorem eliminate (π : E →+ G) (hR : 0 ≤ R) :
    ∃ (K : Type) (_ : AddCommGroup K) (f : G →+ K), Function.Surjective f ∧
    Nonempty (Rectify.Long (f.comp π) R) ∧
    ∀ {T : ℝ} {x : G}, Close (f.comp π) T (f x) → Close π (T+finrank ℝ E*R) x := by
  obtain ⟨W,h₁,h₂⟩ := period_gap π hR
  let V := W.toAddSubgroup.map π
  let f := QuotientAddGroup.mk' V
  have hf (x : G) : f x = 0 ↔ ∃ z ∈ W, π z = x :=
    (QuotientAddGroup.eq_zero_iff x).trans Iff.rfl
  refine ⟨G ⧸ V,inferInstance,f,QuotientAddGroup.mk'_surjective _,⟨⟨W,?_,?_⟩⟩,?_⟩
  · exact fun x hx => (hf _).mpr ⟨x,hx,rfl⟩
  · intro x hx he
    obtain ⟨w,hw,he'⟩ := (hf (π x)).mp he
    have h : x-w ∈ W := h₂ _ (by rw [map_sub,he',sub_self]) (-w) (W.neg_mem hw)
      (by simpa only [sub_neg_eq_add,sub_add_cancel] using hx)
    simpa using W.add_mem h hw
  rintro T x ⟨y,hy,he⟩
  change f (π y) = f x at he
  obtain ⟨w,hw,hz⟩ := (hf (x - π y)).mp (by rw [map_sub,he,sub_self])
  obtain ⟨v,hv,hb⟩ := h₁ _ hw
  exact ⟨y + (w-v),(norm_add_le ..).trans (add_le_add hy hb),
    by rw [map_add,map_sub,hv,sub_zero,hz];abel⟩

#print axioms eliminate
end

end Cyclic.Orders.Joint.MetricWord
end
