import OrdersCoefficientsNearFourGridDefs
import Mathlib.LinearAlgebra.Determinant

/-! Maximum determinant among tuples of actual sample values. Each
coordinate is a column replacement ratio, so its magnitude is at most
one regardless of conditioning. The argument includes the empty basis. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Frame
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] [Nonempty I]
  {r : ℕ}

lemma maximal (f : I → V) (e : Basis (Fin r) ℚ V)
    (a : Fin r → I) (ha : f ∘ a = e) :
    ∃ v : Fin r → I, ∃ B : Basis (Fin r) ℚ V,
      (∀ i, B i = f (v i)) ∧ ∀ x i, |B.repr (f x) i| ≤ 1 := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun u : Fin r → I => |e.det (f ∘ u)|)
    univ_nonempty
  have hp : 0 < |e.det (f ∘ v)| := by
    have h := hv a (mem_univ _)
    rw [ha,e.det_self,abs_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨hi,hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hp))
  refine ⟨v,Basis.mk hi hs.ge,fun i => Basis.mk_apply _ _ i,?_⟩
  intro x i
  have hc := congrArg (fun L : V →ₗ[ℚ] ℚ => L (f x))
    (e.det_smul_mk_coord_eq_det_update hi hs.ge i)
  change e.det (f ∘ v) * (Basis.mk hi hs.ge).repr (f x) i =
    e.det (Function.update (f ∘ v) i (f x)) at hc
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,← abs_mul,hc,← Function.comp_update]
  exact hv _ (mem_univ _)

theorem bounded (f : I → V) (W : Submodule ℚ V) [Module.Finite ℚ W]
    (hW : ∀ i, f i ∈ W) :
    ∃ r ≤ finrank ℚ W, ∃ (v : Fin r → I) (c : I → Fin r → ℚ),
      (∀ x i, |c x i| ≤ 1) ∧ (∀ x, f x = ∑ i, c x i • f (v i)) ∧
      ∀ x y z w, f x-f y = f z-f w → c x-c y = c z-c w := by
  obtain ⟨ι,a,ha,he,hi⟩ := exists_linearIndependent' ℚ f
  let _ : Fintype ι := Fintype.ofInjective a ha
  let U := Submodule.span ℚ (Set.range (f ∘ a))
  have hU : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hW _)
  have hmem (i : I) : f i ∈ U := by
    unfold U
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self i)
  let g (i : I) : U := ⟨f i,hmem i⟩
  let r := Fintype.card ι
  let e : Basis (Fin r) ℚ U := (Basis.span hi).reindex (Fintype.equivFin ι)
  have he' : g ∘ (a ∘ (Fintype.equivFin ι).symm) = e := by
    funext i
    apply Subtype.ext
    rw [show e = _ from rfl,Basis.reindex_apply,Basis.coe_span_apply]
    rfl
  have hr : r ≤ finrank ℚ W := by
    have hr' : finrank ℚ U = r := finrank_eq_card_basis (Basis.span hi)
    exact hr'.symm.le.trans (Submodule.finrank_mono hU)
  obtain ⟨v,B,hB,hb⟩ := maximal g e _ he'
  refine ⟨r,hr,v,fun i => B.equivFun (g i),hb,?_,?_⟩
  · intro x
    have h := congrArg U.subtype (B.sum_repr (g x))
    simpa only [map_sum,map_smul,hB,Basis.equivFun_apply,Submodule.subtype_apply,g] using h.symm
  intro x y z w h
  rw [← map_sub,← map_sub]
  exact congrArg B.equivFun (Subtype.ext h)

#print axioms maximal
#print axioms bounded
end Cyclic.Orders.NearFour.Metric.Frame
end
