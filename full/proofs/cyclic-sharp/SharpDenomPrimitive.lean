import SharpDenomPrimitiveDefs
import SharpDenomNilRadical

/-! The integral, rational, real and torus realizations of a primitive
inclusion, their common range and codimension, and the map on duals. -/

noncomputable section
namespace Cyclic.Sharp
open Coord Vertical
open scoped Classical Matrix Pointwise
set_option autoImplicit false
variable {d s r m k : ℕ}

namespace Primitive

open Module
variable (i : Primitive d s) (j : Primitive s r)

def realRet : Vec d →ₗ[ℝ] Vec s := Split.extend i.retract

theorem ret_cast (n : Z d) : i.realRet (realZ n) = realZ (i.retract n) :=
  Split.extend_cast _ _

theorem real_left (x : Vec s) : i.realRet (i.re x) = x := by
  have h : i.realRet.comp i.re = LinearMap.id := by
    apply Split.lattice_unique
    intro n
    change i.realRet (i.re (realZ n)) = realZ n
    rw [i.cast,i.ret_cast,i.left]
  exact LinearMap.congr_fun h x

theorem re_injective : Function.Injective i.re := Function.LeftInverse.injective i.real_left
theorem iz_injective : Function.Injective i.iz := Function.LeftInverse.injective i.left

theorem re_eq : i.re = Split.extend i.iz := by
  apply Split.lattice_unique
  intro x
  exact (i.cast x).trans (Split.extend_cast _ _).symm

theorem iq_rat (n : Z s) : i.iq (rat n) = rat (i.iz n) := by
  funext k
  have he := (Int.castRingHom ℚ).map_mulVec (LinearMap.toMatrix' i.iz) n k
  rw [LinearMap.toMatrix'_mulVec] at he
  exact he.symm

theorem re_eq_extend : i.re = extendQ i.iq := by
  apply Split.lattice_unique
  intro n
  change i.re (realZ n) = extendQ i.iq (realZ n)
  rw [i.cast,← realQ_rat n, extendQ_apply,iq_rat,realQ_rat]

theorem re_rat (x : VecQ s) : i.re (realQ x) = realQ (i.iq x) := by
  rw [re_eq_extend,extendQ_apply]

theorem iq_injective : Function.Injective i.iq := by
  intro x y he
  have h := congrArg realQ he
  rw [← i.re_rat,← i.re_rat] at h
  funext k
  exact Rat.cast_injective (α := ℝ) (congrFun (i.re_injective h) k)

theorem range_eq : i.re.range = realSpace i.K := by
  rw [i.re_eq_extend,extendQ_range]
  rfl

theorem dimension : finrank ℚ i.K = s :=
  (LinearMap.finrank_range_of_inj i.iq_injective).trans (finrank_fin_fun ℚ)

include i in
theorem le_dim : s ≤ d := by
  have h := i.K.finrank_le
  rw [i.dimension] at h
  exact h.trans_eq (finrank_fin_fun ℚ)

theorem codim : Nil.codim i.K = d-s := by
  rw [Nil.codim,Submodule.finrank_quotient,i.dimension,show finrank ℚ (VecQ d) = d from Module.finrank_fin_fun ℚ]

theorem comp_iq (x : VecQ r) : (i.comp j).iq x = i.iq (j.iq x) := by
  have h : realQ ((i.comp j).iq x) = realQ (i.iq (j.iq x)) := by
    rw [← re_rat,comp_re,j.re_rat,i.re_rat]
  funext k
  exact Rat.cast_injective (α := ℝ) (congrFun h k)

theorem comp_K_le : (i.comp j).K ≤ i.K := by
  rintro _ ⟨x,rfl⟩
  exact ⟨j.iq x,(i.comp_iq j x).symm⟩

theorem comp_codim : Nil.codim (i.comp j).K = Nil.codim i.K + Nil.codim j.K := by
  rw [codim,codim,codim]
  have := i.le_dim
  have := j.le_dim
  omega

def sectionDual : Z s →ₗ[ℤ] Z d := (LinearMap.toMatrix' i.retract)ᵀ.mulVecLin

theorem dual_section (u : Z s) : i.dual (i.sectionDual u) = u := by
  have he : i.retract.comp i.iz = LinearMap.id := LinearMap.ext i.left
  rw [dual,sectionDual,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul,← LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id,
    Matrix.transpose_one,Matrix.one_mulVec]

theorem dual_surjective : Function.Surjective i.dual := fun u => ⟨_,i.dual_section u⟩

theorem dual_pairing (l : Z d) (x : Vec s) :
    pairing (i.dual l) x = pairing l (i.re x) := by
  have he : realZ (i.dual l) =
      ((LinearMap.toMatrix' i.iz).map (fun n => (n:ℝ)))ᵀ *ᵥ realZ l :=
    funext fun j => (Int.castRingHom ℝ).map_mulVec (LinearMap.toMatrix' i.iz)ᵀ l j
  rw [re_eq]
  change realZ (i.dual l) ⬝ᵥ x =
    realZ l ⬝ᵥ ((LinearMap.toMatrix' i.iz).map (fun n => (n:ℝ))) *ᵥ x
  rw [he,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]

theorem dual_char (l : Z d) (x : Torus s) :
    UnitAddTorus.mFourier (i.dual l) x = UnitAddTorus.mFourier l (i.torus x) := by
  rw [← Ext.torus_rep x,i.torus_real,Twist.mFourier_dot,Twist.mFourier_dot]
  exact congrArg Gowers.e (i.dual_pairing l _)

theorem torus_measurable : Measurable i.torus :=
  (Ext.measurable_torus d).comp
    (i.re.continuous_of_finiteDimensional.measurable.comp (Ext.measurable_rep _))

theorem torus_left (x : Torus s) : Ext.torus (i.realRet (Ext.rep (i.torus x))) = x := by
  have h := congrArg i.realRet (Split.split_rep (i.re (Ext.rep x)))
  change i.realRet (Ext.rep (i.torus x) + realZ (Ext.floorTuple (i.re (Ext.rep x)))) =
    i.realRet (i.re (Ext.rep x)) at h
  rw [map_add,i.ret_cast,i.real_left] at h
  have ht := congrArg Ext.torus h
  rw [Ext.torus_add,Ext.torus_rep] at ht
  have hi : Ext.torus (realZ (i.retract (Ext.floorTuple (i.re (Ext.rep x))))) = 0 :=
    Ext.torus_int _
  rwa [hi,add_zero] at ht

theorem torus_injective : Function.Injective i.torus :=
  Function.LeftInverse.injective (g := fun x => Ext.torus (i.realRet (Ext.rep x))) i.torus_left

#print axioms torus_injective
#print axioms comp_K_le
#print axioms codim
#print axioms dual_surjective
#print axioms dual_char
end Primitive
end Cyclic.Sharp
end
