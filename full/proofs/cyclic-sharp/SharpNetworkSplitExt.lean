import SharpNetworkSplitTorus

/-! Split the twisted extension on the real cover, with the corresponding
integer correction at each choice of half-open representatives. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

open Ext

def down (x : Ext M) : Ext u.active × Torus (d-M.rank) :=
  (lift u.active ((u.realEquiv (rep x.base)).1,x.label),torus (u.realEquiv (rep x.base)).2)

def up (y : Ext u.active × Torus (d-M.rank)) : Ext M :=
  lift M (u.realEquiv.symm (rep y.1.base,rep y.2),y.1.label)

lemma down_lift (a : RealSpace d) (k : Z m) :
    u.down (lift M (a,k)) = (lift u.active ((u.realEquiv a).1,k),torus (u.realEquiv a).2) := by
  let t := floorTuple a
  have he := congrArg u.realEquiv (split_rep a)
  rw [map_add,real_cast] at he
  rw [down,lift_base,lift_label]
  conv_rhs => rw [← he]
  rw [Prod.fst_add,Prod.snd_add,torus_add,torus_cast,add_zero]
  have hs := lift_shift u.active (u.realEquiv (rep (torus a))).1
    (k - M *ᵥ t) (u.intEquiv t).1
  rw [← u.factor,sub_add_cancel] at hs
  exact Prod.ext hs.symm rfl

lemma up_lift (a : RealSpace M.rank) (b : RealSpace (d-M.rank)) (k : Z m) :
    u.up (lift u.active (a,k),torus b) = lift M (u.realEquiv.symm (a,b),k) := by
  have he : (rep (torus a),rep (torus b)) + (cast (floorTuple a),cast (floorTuple b)) = (a,b) :=
    Prod.ext (split_rep a) (split_rep b)
  have hs := lift_shift M (u.realEquiv.symm (rep (torus a),rep (torus b)))
    (k - u.active *ᵥ floorTuple a) (u.intEquiv.symm (floorTuple a,floorTuple b))
  rw [u.inverse_factor,sub_add_cancel] at hs
  simp only [up,lift_base,lift_label]
  conv_rhs => rw [← he,map_add,real_cast_symm]
  exact hs.symm

def extEquiv : Ext M ≃+ Ext u.active × Torus (d-M.rank) where
  toFun := u.down
  invFun := u.up
  left_inv := by
    intro x
    rw [down,up_lift,Prod.mk.eta,u.realEquiv.symm_apply_apply,lift_rep]
  right_inv := by
    rintro ⟨x,y⟩
    simp only [up,down_lift,u.realEquiv.apply_symm_apply,lift_rep,torus_rep]
  map_add' := by
    intro x y
    obtain ⟨⟨a,k⟩,rfl⟩ := lift_surjective M x
    obtain ⟨⟨b,l⟩,rfl⟩ := lift_surjective M y
    rw [← map_add,Prod.mk_add_mk,down_lift,down_lift,down_lift,map_add,
      Prod.fst_add,Prod.snd_add,torus_add,Prod.mk_add_mk,← map_add,Prod.mk_add_mk]

theorem ext_lift (a : RealSpace d) (k : Z m) :
    u.extEquiv (lift M (a,k)) = (lift u.active ((u.realEquiv a).1,k),torus (u.realEquiv a).2) :=
  u.down_lift a k

theorem ext_lift_symm (a : RealSpace M.rank) (b : RealSpace (d-M.rank)) (k : Z m) :
    u.extEquiv.symm (lift u.active (a,k),torus b) = lift M (u.realEquiv.symm (a,b),k) :=
  u.up_lift a b k

theorem ext_rep (x : Ext M) :
    u.extEquiv x =
      (lift u.active ((u.realEquiv (rep x.base)).1,x.label),torus (u.realEquiv (rep x.base)).2) := rfl

theorem ext_rep_symm (x : Ext u.active) (y : Torus (d-M.rank)) :
    u.extEquiv.symm (x,y) = lift M (u.realEquiv.symm (rep x.base,rep y),x.label) := rfl

theorem ext_base (x : Ext M) :
    ((u.extEquiv x).1.base,(u.extEquiv x).2) = u.torusEquiv x.base := rfl

theorem ext_label (x : Ext M) :
    (u.extEquiv x).1.label =
      x.label - u.active *ᵥ floorTuple (u.realEquiv (rep x.base)).1 := rfl

theorem ext_shift (a : RealSpace d) (k : Z m) (n : Z d) :
    u.extEquiv (lift M (a+cast n,k+M *ᵥ n)) = u.extEquiv (lift M (a,k)) :=
  congrArg u.extEquiv (lift_shift M a k n)

theorem measurable_extEquiv : Measurable u.extEquiv := by
  have h := u.realEquiv.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    ((measurable_rep _).comp (measurable_base M))
  exact ((measurable_lift u.active).comp (h.fst.prodMk (measurable_label M))).prodMk
    ((measurable_torus _).comp h.snd)

theorem measurable_extEquiv_symm : Measurable u.extEquiv.symm := by
  have h := u.realEquiv.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  exact (measurable_lift M).comp ((h.comp
    (((measurable_rep _).comp ((measurable_base u.active).comp measurable_fst)).prodMk
      ((measurable_rep _).comp measurable_snd))).prodMk ((measurable_label u.active).comp measurable_fst))

def extMeas : Ext M ≃ᵐ Ext u.active × Torus (d-M.rank) :=
  ⟨u.extEquiv.toEquiv,u.measurable_extEquiv,u.measurable_extEquiv_symm⟩

#print axioms extEquiv
#print axioms ext_lift
#print axioms measurable_extEquiv
#print axioms measurable_extEquiv_symm

end Split
end Cyclic.Sharp
end
