import OrdersFractionAlphabet

/-! Choose coordinate positions injective on an
affine plane. Their number is bounded by the parameter
dimension, independently of the ambient dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}


lemma visible_minor (F : Vec r →ₗ[ℝ] Vec d) :
    ∃ k ≤ r, ∃ a : Fin k → Fin d, ∀ x : Vec r, (∀ j, F x (a j) = 0) → F x = 0 := by
  let v := fun i : Fin d => (fun j : Fin r => F (Pivot.axis j) i)
  have he (x : Vec r) (i : Fin d) : dot x (v i) = F x i := by
    rw [Periods.dot_apply]
    conv_rhs => rw [← Pivot.expansion x,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul];rfl
  obtain ⟨g,hg,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range v)
  choose a ha using hg
  have hk : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ r :=
    (Submodule.finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨_,hk,a,?_⟩
  intro x hx
  have hz : Submodule.span ℝ (Set.range g) ≤ (dot x).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← ha j,he,hx]
  rw [hspan] at hz
  funext i
  rw [Pi.zero_apply,← he]
  exact LinearMap.mem_ker.mp (hz (Submodule.subset_span (Set.mem_range_self i)))

lemma affine_minor (F : Vec r →ₗ[ℝ] Vec d) (c : Vec d) :
    ∃ k ≤ r, ∃ a : Fin k → Fin d, ∀ x y : Vec r,
      (∀ j, (c+F x) (a j) = (c+F y) (a j)) → c+F x = c+F y := by
  obtain ⟨k,hk,a,ha⟩ := visible_minor F
  refine ⟨k,hk,a,?_⟩
  intro x y h
  apply congrArg (c+·)
  rw [← sub_eq_zero,← map_sub]
  apply ha
  intro j
  rw [map_sub,Pi.sub_apply,sub_eq_zero]
  exact add_left_cancel (h j)

#print axioms visible_minor
#print axioms affine_minor

end Cyclic.Orders.Joint.Fraction
end
