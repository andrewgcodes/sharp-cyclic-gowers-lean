import OrdersNearFourSlopeDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-! Removing short periods. Each added direction costs one
unit of covering radius by rounding its last coefficient. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Submodule Module
open scoped Classical
set_option autoImplicit false
variable {r : ℕ} {U : Vec r} {R : ℝ} {W : Submodule ℝ (Vec r)}

private def Covered (U : Vec r) (R : ℝ) (W : Submodule ℝ (Vec r)) : Prop :=
  (∀ w ∈ W, read U w = 0) ∧ ∀ w ∈ W, ∃ z, Period U z ∧ ‖w-z‖ ≤ finrank ℝ W * R

lemma Period.plus {x y : Vec r} (hx : Period U x) (hy : Period U y) : Period U (x+y) := by
  refine ⟨by rw [map_add,hx.1,hy.1,zero_add],?_⟩
  intro i
  obtain ⟨n,hn⟩ := hx.2 i
  obtain ⟨m,hm⟩ := hy.2 i
  exact ⟨n+m,by simp [hn,hm]⟩

lemma Period.scale {x : Vec r} (hx : Period U x) (n : ℤ) : Period U ((n:ℝ) • x) := by
  refine ⟨by rw [map_smul,hx.1,smul_zero],?_⟩
  intro i
  obtain ⟨m,hm⟩ := hx.2 i
  exact ⟨n*m,by simp [hm]⟩

private lemma Covered.grow (h : Covered U R W) (hR : 0 ≤ R)
    {z : Vec r} (hz : Period U z) {w : Vec r} (hw : w ∈ W)
    (hd : ‖z-w‖ ≤ R) (hne : z ∉ W) : Covered U R (W ⊔ ℝ ∙ z) := by
  have ht : W < W ⊔ ℝ ∙ z := lt_of_le_of_ne le_sup_left (fun he =>
    hne (he.symm ▸ (show z ∈ W ⊔ ℝ ∙ z from (show ℝ ∙ z ≤ W ⊔ ℝ ∙ z from le_sup_right) (mem_span_singleton_self z))))
  have hr : (finrank ℝ W:ℝ)+1 ≤ finrank ℝ (↥(W ⊔ ℝ ∙ z)) := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt ht
  constructor
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
    rw [map_add,map_smul,h.1 _ ha,hz.1,smul_zero,zero_add]
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  let t := Int.fract c
  have ht' : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg c)]
    exact (Int.fract_lt_one c).le
  obtain ⟨v,hv,hb⟩ := h.2 _ (W.add_mem ha (W.smul_mem t hw))
  refine ⟨v + (⌊c⌋:ℝ) • z,hv.plus (hz.scale _),?_⟩
  have he : a + c • z - (v + (⌊c⌋:ℝ) • z) = a + t • w - v + t • (z-w) := by
    unfold t Int.fract
    module
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hb ((norm_smul_le _ _).trans
    ((mul_le_mul ht' hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))).trans ?_)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hr hR

theorem gap (U : Vec r) (hR : 0 ≤ R) : ∃ W, Gap U W R := by
  let S := (Finset.range (r+1)).filter
    (fun n => ∃ W, Covered U R W ∧ finrank ℝ W = n)
  have hmax (W : Submodule ℝ (Vec r)) : finrank ℝ W ≤ r := by
    simpa [Vec] using Submodule.finrank_le W
  have mem (W : Submodule ℝ (Vec r)) (hw : Covered U R W) : finrank ℝ W ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax W)),W,hw,rfl⟩
  have hb : Covered U R ⊥ := by
    refine ⟨by simp,?_⟩
    intro x hx
    rw [show x = 0 from hx]
    exact ⟨0,⟨map_zero _,Coord.integral_zero⟩,by simp⟩
  have hn : S.Nonempty := ⟨_,mem _ hb⟩
  obtain ⟨W,hw,he⟩ := (Finset.mem_filter.mp (S.max'_mem hn)).2
  refine ⟨W,hw.1,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hd⟩ := hw.2 x hx
    exact ⟨z,hz,hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax _)) hR)⟩
  intro z hz w hw' hd
  by_contra hne
  have ht : W < W ⊔ ℝ ∙ z := lt_of_le_of_ne le_sup_left (fun h =>
    hne (h.symm ▸ (show z ∈ W ⊔ ℝ ∙ z from (show ℝ ∙ z ≤ W ⊔ ℝ ∙ z from le_sup_right) (mem_span_singleton_self z))))
  have hh := Finset.le_max' S _ (mem _ (hw.grow hR hz hw' hd hne))
  exact (Submodule.finrank_lt_finrank_of_lt ht).not_ge (hh.trans_eq he.symm)

#print axioms gap
end Cyclic.Orders.NearFour.Slope
end
