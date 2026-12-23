import OrdersDenomQuotBasis
import SharpDenomSparseFactor

/-! Real projection to the selected axes and its coordinate section.
The kernel is the real span of the original rational subspace.
One denominator works for all points of any bounded-denominator set. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

open Cyclic.Sharp.Vertical
namespace QuotBasis
variable {W : Submodule ℚ (VecQ d)} (P : QuotBasis W e)

def proj : Vec d →ₗ[ℝ] Vec e := extendQ P.projQ

def lift : Vec e →ₗ[ℝ] Vec d := Fintype.linearCombination ℝ (fun j => axis (P.key j) 1)

theorem lift_key (x : Vec e) (j : Fin e) : P.lift x (P.key j) = x j := by
  simp [lift,Fintype.linearCombination_apply,Finset.sum_apply,axis,P.key.injective.eq_iff]

theorem lift_off (x : Vec e) {i : Fin d} (hi : i ∉ Set.range P.key) : P.lift x i = 0 := by
  have he (j : Fin e) : i ≠ P.key j := fun h => hi ⟨j,h.symm⟩
  simp [lift,Fintype.linearCombination_apply,Finset.sum_apply,axis,he]

theorem lift_axis (j : Fin e) (t : ℝ) : P.lift (axis j t) = axis (P.key j) t := by
  funext i
  by_cases h : i ∈ Set.range P.key
  · obtain ⟨l,rfl⟩ := h
    rw [lift_key]
    simp [axis,P.key.injective.eq_iff]
  rw [lift_off P _ h,axis,if_neg (fun e => h ⟨j,e.symm⟩)]

theorem proj_realQ (x : VecQ d) : P.proj (realQ x) = realQ (P.projQ x) :=
  extendQ_apply _ _

theorem proj_unit (i : Fin d) : P.proj (axis i 1) = realQ (P.projQ (Pi.single i 1)) := by
  rw [← realQ_unit,proj_realQ]

theorem proj_axis (j : Fin e) (t : ℝ) : P.proj (axis (P.key j) t) = axis j t := by
  rw [axis_scale _ t,map_smul,proj_unit,P.pivot,realQ_unit,← axis_scale]

@[simp] theorem proj_lift (x : Vec e) : P.proj (P.lift x) = x := by
  rw [← unit_expansion x]
  simp only [map_sum,map_smul,lift_axis,proj_axis]

theorem proj_onto : Function.Surjective P.proj := fun x => ⟨_,P.proj_lift x⟩

theorem projQ_onto : Function.Surjective P.projQ := by
  intro x
  refine ⟨∑ j, x j • Pi.single (P.key j) 1,?_⟩
  funext i
  simp [map_sum,map_smul,P.pivot,Finset.sum_apply,Pi.single_apply]

include P in
theorem dim_eq : e = finrank ℚ (VecQ d ⧸ W) := by
  have hr := P.projQ.finrank_range_add_finrank_ker
  rw [P.ker,LinearMap.range_eq_top.mpr P.projQ_onto,finrank_top,finrank_fin_fun] at hr
  exact Nat.add_right_cancel (hr.trans W.finrank_quotient_add_finrank.symm)

theorem kernel : P.proj.ker = realSpace W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply realSpace_le
    intro x hx
    rw [LinearMap.mem_ker,P.proj_realQ,show P.projQ x = 0 from
      LinearMap.mem_ker.mp (P.ker.symm ▸ hx),realQ_zero]
  · rw [realSpace_finrank]
    have hq := P.projQ.finrank_range_add_finrank_ker
    have hr := P.proj.finrank_range_add_finrank_ker
    rw [P.ker,LinearMap.range_eq_top.mpr P.projQ_onto,finrank_top,
      finrank_fin_fun,finrank_fin_fun] at hq
    rw [LinearMap.range_eq_top.mpr P.proj_onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at hr
    omega

theorem proj_eq (x y : Vec d) : P.proj x = P.proj y ↔ x - y ∈ realSpace W := by
  rw [← P.kernel,LinearMap.mem_ker,map_sub,sub_eq_zero]

theorem proj_apply (x : Vec d) (j : Fin e) :
    P.proj x j = ∑ i, (P.projQ (Pi.single i 1) j : ℝ) * x i := by
  conv_lhs => rw [← unit_expansion x,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,proj_unit,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl

theorem proj_denom :
    ∃ q : ℕ, 0 < q ∧ ∀ x, integral x → integral ((q:ℝ) • P.proj x) := by
  obtain ⟨q,hq,hs⟩ := Sharp.Sparse.clear_array (fun p : Fin e × Fin d =>
    P.projQ (Pi.single p.2 1) p.1)
  choose z hz using hs q dvd_rfl
  refine ⟨q,hq,fun x hx j => ?_⟩
  choose a ha using hx
  refine ⟨∑ i, z (j,i)*a i,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,proj_apply,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (z (j,i) : ℝ) = (q:ℝ) * (P.projQ (Pi.single i 1) j:ℝ) := by
    exact_mod_cast hz (j,i)
  rw [Int.cast_mul,h,mul_assoc,ha]

#print axioms proj_lift
#print axioms kernel
#print axioms proj_denom
end QuotBasis
end Cyclic.Orders.Nil
end
