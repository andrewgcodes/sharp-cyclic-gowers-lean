import OrdersMomentsNearFourRoundBase
import OrdersCoefficientsNearFourSeparateDefs
import Mathlib.Tactic.Module

/-! For an arbitrary additive map, remove periods short modulo the
directions already removed. No topology on the target is required. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Separate

open Submodule
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {R : ℝ} {W : Submodule ℝ E}

def Covered (π : E →+ G) (R : ℝ) (W : Submodule ℝ E) : Prop :=
  ∀ x ∈ W, Close π ((finrank ℝ W:ℝ)*R) (π x)

lemma grow_strict {z : E} (hne : z ∉ W) : W < W ⊔ ℝ ∙ z :=
  lt_of_le_of_ne le_sup_left fun he => hne (he.symm ▸
    (show z ∈ W ⊔ ℝ ∙ z from (show ℝ ∙ z ≤ W ⊔ ℝ ∙ z from le_sup_right)
      (mem_span_singleton_self z)))

variable [FiniteDimensional ℝ E]

lemma Covered.grow (h : Covered π R W) (hR : 0 ≤ R)
    {z w : E} (hz : π z = 0) (hw : w ∈ W) (hd : ‖z-w‖ ≤ R) (hne : z ∉ W) :
    Covered π R (W ⊔ ℝ ∙ z) := by
  have hr : (finrank ℝ W:ℝ) + 1 ≤ finrank ℝ (↥(W ⊔ ℝ ∙ z)) := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt (grow_strict hne)
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  let t := Int.fract c
  have ht : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg c)]
    exact (Int.fract_lt_one c).le
  obtain ⟨v,hv,hb⟩ := h _ (W.add_mem ha (W.smul_mem t hw))
  refine ⟨v + t • (z-w),?_,?_⟩
  · have ht' := (norm_smul_le t (z-w)).trans
      ((mul_le_mul ht hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    refine (norm_add_le _ _).trans ((add_le_add hv ht').trans ?_)
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hr hR
  · rw [map_add,hb,← map_add,show a + t • w + t • (z-w) =
        a + c • z - (⌊c⌋:ℝ) • z by unfold t Int.fract; module,
        Int.cast_smul_eq_zsmul,map_sub,map_zsmul,hz,smul_zero,sub_zero]

theorem gap (π : E →+ G) (hR : 0 ≤ R) :
    ∃ W : Submodule ℝ E, Covered π R W ∧
      ∀ z, π z = 0 → ∀ w ∈ W, ‖z-w‖ ≤ R → z ∈ W := by
  let S := (Finset.range (finrank ℝ E + 1)).filter
    (fun n => ∃ W, Covered π R W ∧ finrank ℝ W = n)
  have mem (W : Submodule ℝ E) (hw : Covered π R W) : finrank ℝ W ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W)),W,hw,rfl⟩
  have hb : Covered π R ⊥ := by
    intro x hx
    rw [show x = 0 from hx]
    exact ⟨0,by simp,rfl⟩
  have hn : S.Nonempty := ⟨_,mem _ hb⟩
  obtain ⟨W,hw,he⟩ := (mem_filter.mp (S.max'_mem hn)).2
  refine ⟨W,hw,?_⟩
  intro z hz w hw' hd
  by_contra hne
  have hh := Finset.le_max' S _ (mem _ (hw.grow hR hz hw' hd hne))
  exact (Submodule.finrank_lt_finrank_of_lt (grow_strict hne)).not_ge (hh.trans_eq he.symm)

omit [FiniteDimensional ℝ E] in
lemma retract (π : E →+ G) (W : Submodule ℝ E) :
    ∃ L : G →+ G, (∀ x, L x = 0 ↔ ∃ w ∈ W, π w = x) ∧
      ∀ x, ∃ w ∈ W, π w = x - L x := by
  let ι := π.comp W.subtype.toAddMonoidHom
  let h : DivisibleBy ι.range ℤ := SnapGrid.divisible_range ι
  obtain ⟨f,hf⟩ := extend_of_kernel ι ι.rangeRestrict (fun x hx => Subtype.ext hx)
  let F := ι.range.subtype.comp f
  have hv (x : G) : ∃ w ∈ W, π w = F x := by
    obtain ⟨w,hw⟩ := ι.rangeRestrict_surjective (f x)
    exact ⟨w,w.property,congrArg Subtype.val hw⟩
  refine ⟨AddMonoidHom.id G - F,fun x => ⟨?_,?_⟩,?_⟩
  · intro hx
    change x - F x = 0 at hx
    obtain ⟨w,hw,he⟩ := hv x
    exact ⟨w,hw,he.trans (sub_eq_zero.mp hx).symm⟩
  · rintro ⟨w,hw,rfl⟩
    apply sub_eq_zero.mpr
    exact congrArg Subtype.val (hf ⟨w,hw⟩).symm
  · intro x
    change ∃ w ∈ W, π w = x - (x - F x)
    rw [sub_sub_cancel]
    exact hv x

#print axioms gap
#print axioms retract
end Separate
end Cyclic.Orders.NearFour.Metric
end
