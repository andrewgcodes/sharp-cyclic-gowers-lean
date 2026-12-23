import OrdersRectObserve
import OrdersOrderedBasic

/-! Projecting the one free input. Joint errors are transported by
postcomposition on whole function spaces, with no cost in dimension. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Sharp.Select Ordered Records Finset
open Cube (values pr pr_mono)
open scoped Classical
set_option autoImplicit false

variable {H U Z W V X I J : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup V] [Module ℚ V] {r n l : ℕ}

def combine [Fintype I] (c : H → I → ℚ) : (I → V) →ₗ[ℚ] (H → V) :=
  LinearMap.pi (fun x => ∑ i, c x i • (LinearMap.proj i : (I → V) →ₗ[ℚ] V))

lemma combine_apply [Fintype I] (c : H → I → ℚ) (g : I → V) (x : H) :
    combine c g x = ∑ i, c x i • g i := by
  simp [combine,LinearMap.sum_apply]

variable [Fintype H]

lemma on_fibres {F : H → Row r H U} {C : U →ₗ[ℚ] Z}
    {P : Idx n → Row r H Z} {k : H → Idx n}
    (he : D r n (fun z x => C (F x z) - P (k x) z))
    (Y : H → Row r H U) (hy : ∀ x, Y x ∈ fibres F k)
    (M : U →ₗ[ℚ] V) (hm : C.ker ≤ M.ker) :
    D r n (fun z x => M (Y x z)) := by
  let K := {p : H × H // k p.1 = k p.2}
  let g : K → Row r H U := fun i => F i.val.1 - F i.val.2
  have h (x : H) : ∃ c : K → ℚ, ∑ i, c i • g i = Y x :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hy x)
  choose c hc using h
  obtain ⟨L,hL⟩ := factor hm
  let R : (H → Z) →ₗ[ℚ] (K → V) := LinearMap.pi fun i =>
    L.comp ((LinearMap.proj i.val.1 : (H → Z) →ₗ[ℚ] Z) - (LinearMap.proj i.val.2 : (H → Z) →ₗ[ℚ] Z))
  have hd : D r n (fun z i => M (g i z)) := by
    have heq : (fun z => R (fun x => C (F x z) - P (k x) z)) = (fun z i => M (g i z)) := by
      funext z i
      change L ((C (F i.val.1 z) - P (k i.val.1) z) -
         (C (F i.val.2 z) - P (k i.val.2) z)) = M (F i.val.1 z - F i.val.2 z)
      rw [i.property,sub_sub_sub_cancel_right,←map_sub,hL]
    rw [← heq]
    exact he.map R
  have heq : (fun z => combine c (fun i => M (g i z))) = fun z x => M (Y x z) := by
    funext z x
    rw [← hc x,combine_apply]
    simp only [Finset.sum_apply, Pi.smul_apply,map_sum,map_smul]
  rw [← heq]
  exact hd.map (combine c)

variable [AddCommGroup H]

omit [AddCommGroup H] in
lemma cut (F : H → Row r H U) (C : U →ₗ[ℚ] Z) (n : ℕ) (V : Type)
    [AddCommGroup V] [Module ℚ V] :
    ∃ S : Submodule ℚ (Row r H U), rangeSize (values F) S.dualAnnihilator ≤ (2:ℝ)^n ∧
      (BottomErr r n (fun x z => C (F x z)) →
      ∀ Y : H → Row r H U, (∀ x, Y x ∈ S) →
      ∀ M : U →ₗ[ℚ] V, C.ker ≤ M.ker → D r n (fun z x => M (Y x z))) := by
  by_cases h : BottomErr r n (fun x z => C (F x z))
  · obtain ⟨P,k,hP⟩ := h
    exact ⟨fibres F k,fibres_small F k,fun _ => on_fibres hP⟩
  · let k : H → Idx n := fun _ => ⟨0,by positivity⟩
    exact ⟨fibres F k,fibres_small F k,fun hh => (h hh).elim⟩

lemma projected {F : H → Row r H U} (hF : Bottom r n F)
    (W : Forms (Row r H U)) (hW : rangeSize (values F) W ≤ (2:ℝ)^l) :
    ∃ (π : Row r H U →ₗ[ℚ] Row r H U), (∀ v, π (π v) = π v) ∧
      (∀ x, π (F x) ∈ W.dualCoannihilator) ∧
      Bottom r n (fun x => π (F x)) ∧ BottomErr r l ((fun x => π (F x)) - F) := by
  let S := Submodule.span ℚ (Set.range F)
  let K := S ⊓ W.dualCoannihilator
  let π := proj K
  have hm (x : H) : π (F x) ∈ K := proj_mem K _
  refine ⟨π,fun v => proj_eq K (proj_mem K v),fun x => (hm x).2,⟨hF.1.map π,?_⟩,?_⟩
  · have hc (x : H) : ∃ c : H → ℚ, ∑ i, c i • F i = π (F x) :=
      (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hm x).1
    choose c hc using hc
    have he : (fun z => combine c (fun i => F i z)) = fun z x => π (F x) z := by
      funext z x
      rw [←hc x,combine_apply]
      simp only [Finset.sum_apply,Pi.smul_apply]
    rw [←he]
    exact hF.2.map (combine c)
  · have hl : levels (evaluation (values F) W) ≤ 2^l := by
      unfold rangeSize at hW
      exact_mod_cast hW
    obtain ⟨k,hk⟩ := encoding hl
    let a (x : H) : values F := ⟨F x,Cube.value_mem F x⟩
    obtain ⟨f,hf⟩ := rep (fun x => k (a x))
    refine ⟨fun i => π (F (f i)) - F (f i),fun x => k (a x),?_⟩
    have hd (x : H) : π (F x) - F x = π (F (f (k (a x)))) - F (f (k (a x))) := by
      let y := f (k (a x))
      have he : evaluation (values F) W (a y) = evaluation (values F) W (a x) := hk _ _ (hf x)
      have hx (i : H) : F i ∈ S := Submodule.subset_span ⟨i,rfl⟩
      have hy : F y - F x ∈ K := by
        refine ⟨S.sub_mem (hx y) (hx x),(Submodule.mem_dualCoannihilator _).mpr ?_⟩
        intro φ hφ
        rw [map_sub,sub_eq_zero]
        exact (form_equality _ _).mp he φ hφ
      have hp : π (F y - F x) = F y - F x := proj_eq K hy
      rw [map_sub] at hp
      change π (F x) - F x = π (F y) - F y
      calc
        _ = π (F y) - F y - ((π (F y) - π (F x)) - (F y - F x)) := by abel
        _ = _ := by rw [hp,sub_self,sub_zero]
    have hz : (fun z x => ((fun x => π (F x)) - F) x z -
        (π (F (f (k (a x)))) - F (f (k (a x)))) z) = (0 : Row r H (H → U)) := by
      funext z x
      exact sub_eq_zero.mpr (congrFun (hd x) z)
    rw [hz]
    exact D.zero

#print axioms on_fibres
#print axioms projected
end Cyclic.Orders.Rect
end
