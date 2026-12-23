import SharpDenomGaugeReal
import SharpNetworkSplitFreq

/-! A subtorus parametrization with an integral left inverse.
Dimensions are independent parameters, so the same interface can
be used after any number of primitive restrictions. -/

noncomputable section
namespace Cyclic.Sharp
open Coord Vertical
open scoped Classical Matrix Pointwise
set_option autoImplicit false
variable {d s r m k : ℕ}


structure Primitive (d s : ℕ) where
  iz : Z s →ₗ[ℤ] Z d
  re : Vec s →ₗ[ℝ] Vec d
  retract : Z d →ₗ[ℤ] Z s
  left : ∀ n, retract (iz n) = n
  cast : ∀ n, re (realZ n) = realZ (iz n)

namespace Primitive

variable (i : Primitive d s) (j : Primitive s r) {N : Matrix (Fin m) (Fin d) ℤ}

def id (d : ℕ) : Primitive d d :=
  ⟨LinearMap.id,LinearMap.id,LinearMap.id,fun _ => rfl,fun _ => rfl⟩

def comp : Primitive d r where
  iz := i.iz.comp j.iz
  re := i.re.comp j.re
  retract := j.retract.comp i.retract
  left n := by simp only [LinearMap.comp_apply,i.left,j.left]
  cast n := by simp only [LinearMap.comp_apply,j.cast,i.cast]

def ofSplit (u : Split N) : Primitive d (d-N.rank) where
  iz := u.intEquiv.symm.toLinearMap.comp (LinearMap.inr ℤ _ _)
  re := u.realEquiv.symm.toLinearMap.comp (LinearMap.inr ℝ _ _)
  retract := (LinearMap.snd ℤ _ _).comp u.intEquiv.toLinearMap
  left n := congrArg Prod.snd (u.intEquiv.apply_symm_apply (0,n))
  cast n := by
    simpa only [Split.cast_zero] using! u.real_cast_symm 0 n

theorem ofSplit_re (u : Split N) (x : Vec (d-N.rank)) :
    (ofSplit u).re x = u.realEquiv.symm (0,x) := rfl

theorem ofSplit_iz (u : Split N) (n : Z (d-N.rank)) :
    (ofSplit u).iz n = u.intEquiv.symm (0,n) := rfl

theorem comp_re (x : Vec r) : (i.comp j).re x = i.re (j.re x) := rfl
theorem comp_iz (n : Z r) : (i.comp j).iz n = i.iz (j.iz n) := rfl

def iq : VecQ s →ₗ[ℚ] VecQ d := ((LinearMap.toMatrix' i.iz).map (fun x => (x:ℚ))).mulVecLin
def K : Submodule ℚ (VecQ d) := i.iq.range
def dual : Z d →ₗ[ℤ] Z s := (LinearMap.toMatrix' i.iz)ᵀ.mulVecLin

theorem real_map (x : Vec s) :
    Ext.torus (i.re (Ext.rep (Ext.torus x))) = Ext.torus (i.re x) := by
  have h := congrArg i.re (Split.split_rep x)
  change i.re (Ext.rep (Ext.torus x) + realZ (Ext.floorTuple x)) = i.re x at h
  rw [map_add,i.cast] at h
  conv_rhs => rw [← h,Ext.torus_add,show Ext.torus (realZ (i.iz (Ext.floorTuple x))) = 0 from
    Ext.torus_int _,add_zero]

def torus : Torus s →+ Torus d :=
  AddMonoidHom.mk' (fun x => Ext.torus (i.re (Ext.rep x))) (by
    intro x y
    have h := i.real_map (Ext.rep x + Ext.rep y)
    rw [Ext.torus_add,Ext.torus_rep,Ext.torus_rep,map_add,Ext.torus_add] at h
    exact h)

theorem torus_real (x : Vec s) : i.torus (Ext.torus x) = Ext.torus (i.re x) :=
  i.real_map x

theorem ofSplit_torus (u : Split N) : (ofSplit u).torus = u.kernelTorus :=
  AddMonoidHom.ext fun v => (u.kernel_real v).symm

theorem comp_torus (x : Torus r) : (i.comp j).torus x = i.torus (j.torus x) :=
  (i.torus_real (j.re (Ext.rep x))).symm

#print axioms ofSplit
#print axioms ofSplit_torus
#print axioms comp_torus
end Primitive
end Cyclic.Sharp
end
