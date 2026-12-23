import OrdersOrderedNearFourBasic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Integerization simultaneous for a finite list of possible affine
readouts. Only the input functions are enumerated. The coefficients
range over a whole real vector space. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift

variable {H I : Type}

theorem avoid (w : H → I → ℤ) (s : Finset (Submodule ℝ (H → ℝ))) :
    ∃ f : (I → ℤ) →+ ℤ, ∀ P ∈ s, (fun x => (f (w x) : ℝ)) ∈ P →
      ∀ i, (fun x => (w x i : ℝ)) ∈ P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert P s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : ∀ i, (fun x => (w x i : ℝ)) ∈ P
    · refine ⟨f,fun Q hQ he => ?_⟩
      rcases mem_insert.mp hQ with rfl|hq
      · exact h
      exact hf Q hq he
    push Not at h
    obtain ⟨i,hi⟩ := h
    let u := fun x => (f (w x) : ℝ)
    let v := fun x => (w x i : ℝ)
    have unique (Q : Submodule ℝ (H → ℝ)) :
        ∃ t : ℤ, ∀ a : ℤ, v ∉ Q → u + (a:ℝ) • v ∈ Q → a = t := by
      by_cases ht : ∃ t : ℤ, u + (t:ℝ) • v ∈ Q
      · obtain ⟨t,ht⟩ := ht
        refine ⟨t,fun a hq ha => ?_⟩
        by_contra hn
        have hne : (a:ℝ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
        have hh := Q.sub_mem ha ht
        rw [add_sub_add_left_eq_sub,← sub_smul] at hh
        exact hq ((Q.smul_mem_iff hne).mp hh)
      exact ⟨0,fun a _ ha => (ht ⟨a,ha⟩).elim⟩
    choose t ht using unique
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ((insert P s).image t)
    let g : (I → ℤ) →+ ℤ := f + a • Pi.evalAddMonoidHom (fun _ : I => ℤ) i
    have he : (fun x => (g (w x) : ℝ)) = u + (a:ℝ) • v := by
      funext x
      change ((f (w x) + a • (w x i):ℤ):ℝ) = (f (w x):ℝ) + (a:ℝ) * w x i
      simp
    refine ⟨g,fun Q hQ hg => ?_⟩
    rw [he] at hg
    have hv : v ∈ Q := by
      by_contra hv
      exact ha (mem_image.mpr ⟨Q,hQ,(ht Q a hv hg).symm⟩)
    rcases mem_insert.mp hQ with rfl|hq
    · exact (hi hv).elim
    apply hf Q hq
    have hh := Q.sub_mem hg (Q.smul_mem (a:ℝ) hv)
    rw [add_sub_cancel_right] at hh
    exact hh

variable [AddCommGroup V] [Module ℝ V]

def aff (D : H → Prop) (Z : H → Vec d) (V : Type) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ (H → V) where
  carrier := {q | ∃ (U : Vec d →ₗ[ℝ] V) (c : V), ∀ x, D x → q x = c + U (Z x)}
  zero_mem' := ⟨0,0,fun _ _ => (add_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨U,c,hu⟩ ⟨W,b,hw⟩
    exact ⟨U+W,c+b,fun x hx => by rw [Pi.add_apply,hu x hx,hw x hx,LinearMap.add_apply];abel⟩
  smul_mem' := by
    rintro t _ ⟨U,c,hu⟩
    exact ⟨t • U,t • c,fun x hx => by rw [Pi.smul_apply,hu x hx,smul_add]; rfl⟩

theorem reconstruct {D : H → Prop} {Z : H → Vec d} (q : H → V)
    [Fintype I] (w : H → I → ℤ) (v : I → V)
    (hw : ∀ x, q x = ∑ i, w x i • v i)
    (h : ∀ i, (fun x => (w x i : ℝ)) ∈ aff D Z ℝ) :
    q ∈ aff D Z V := by
  have hg : q = ∑ i, fun x => w x i • v i := by funext x; rw [Finset.sum_apply]; exact hw x
  rw [hg]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨U,c,hu⟩ := h i
  refine ⟨U.smulRight (v i), c • v i,fun x hx => ?_⟩
  rw [LinearMap.smulRight_apply,← add_smul,← hu x hx,Int.cast_smul_eq_zsmul]

theorem integer_model [Fintype H] (q : H → V) :
    ∃ (d : ℕ) (w : H → Fin d → ℤ) (v : Fin d → V),
      (∀ x, q x = ∑ i, w x i • v i) ∧
      ∀ x y z t, q x+q y=q z+q t → w x+w y=w z+w t := by
  let U := Submodule.span ℤ (Set.range q)
  let : Module.Finite ℤ U := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  have : IsAddTorsionFree V := .of_module_rat V
  let b := Module.finBasis ℤ U
  let y := fun x => (⟨q x,Submodule.subset_span ⟨x,rfl⟩⟩ : U)
  refine ⟨Module.finrank ℤ U,fun x => b.equivFun (y x),fun i => (b i).val,?_,?_⟩
  · intro x
    have h := congrArg U.subtype (b.sum_repr (y x))
    simp only [map_sum,map_smul,Submodule.subtype_apply] at h
    exact h.symm
  · intro x y z t h
    rw [← map_add,← map_add]
    exact congrArg b.equivFun (Subtype.ext h)

end GraphLift
end Cyclic.Orders.NearFour
end
