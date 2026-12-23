import OrdersDropNearFourRank
import OrdersDropExactFourBand
import Mathlib.LinearAlgebra.Dimension.Localization

/-! Projecting the lifts away from the error directions is an integral
map to a free lattice. Height is immaterial for this projection. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Flat
open Module

variable {ι : Type} [Fintype ι] {d r : ℕ}

lemma project (P : Fin d → ι → ℤ) (a : ι) (ha : ∀ i, P i a = 0) :
    ∃ (r : ℕ) (f : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ)),
      (∀ i, f (P i) = 0) ∧ (∀ x, f x = 0 → x a = 0) ∧ finrank ℤ f.ker ≤ d := by
  let M := Extract.rational ι
  let W := Submodule.span ℚ (Set.range fun i => M (P i))
  let L := (W.mkQ.restrictScalars ℤ).comp M
  have : Module.Finite ℤ L.range := Module.Finite.range L
  have : IsAddTorsionFree ((ι → ℚ) ⧸ W) := .of_isTorsionFree ℚ _
  have : Module.IsTorsionFree ℤ L.range := inferInstance
  let e := (finBasis ℤ L.range).equivFun
  let f := e.toLinearMap.comp L.rangeRestrict
  have hf (x) : f x = 0 ↔ M x ∈ W := by
    change e (L.rangeRestrict x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective,Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero W
  refine ⟨_,f,fun i => (hf _).mpr (Submodule.subset_span ⟨i,rfl⟩),?_,?_⟩
  · have he : W ≤ LinearMap.ker (LinearMap.proj a : (ι → ℚ) →ₗ[ℚ] ℚ) := by
      rw [show W = _ from rfl,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      change (P i a : ℚ) = 0
      rw [ha,Int.cast_zero]
    intro x hx
    have h : (x a : ℚ) = 0 := he ((hf x).mp hx)
    exact Int.cast_eq_zero.mp h
  · let T := f.ker.map M
    have he : Submodule.span ℚ (T : Set (ι → ℚ)) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact (hf x).mp hx
    have hm : finrank ℤ f.ker = finrank ℤ T :=
      (Submodule.equivMapOfInjective M Extract.rat_inj f.ker).finrank_eq
    have hr := Submodule.finrank_mono he
    rw [Submodule.finrank_span_eq_finrank ℚ] at hr
    exact hm.trans_le (hr.trans ((finrank_range_le_card (R:=ℚ) (fun i => M (P i))).trans_eq (Fintype.card_fin _)))

lemma restore (f : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ)) {S : Set (ι → ℤ)}
    (hs : finrank ℤ (vectorSpan ℤ (f '' S)) ≤ d) :
    finrank ℤ (vectorSpan ℤ S) ≤ d + finrank ℤ f.ker := by
  let L := vectorSpan ℤ S
  let g := f.domRestrict L
  have h := g.ker.finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq g.quotKerEquivRange] at h
  have he : g.range = vectorSpan ℤ (f '' S) :=
    (LinearMap.range_domRestrict L f).trans (f.toAffineMap.map_vectorSpan (s:=S))
  have hk : g.ker.map L.subtype ≤ f.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hu := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hu
  exact h.symm.trans_le (Nat.add_le_add ((congrArg (fun V : Submodule ℤ (Fin r → ℤ) => finrank ℤ V) he).trans_le hs) hu)

end Flat
end Cyclic.Orders.NearFour.Exact
end
