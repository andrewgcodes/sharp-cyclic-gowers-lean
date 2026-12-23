import SharpShortThickSplit
import SharpNetworkSplit

/-! Split an extension using a larger list of horizontal constraints.
The reduced carry need not have full column rank. The integral change
of basis comes from the full list, and the label correction comes from
the original carry matrix. -/
noncomputable section
namespace Cyclic.Sharp.Thick.Product
open MeasureTheory Finset Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false

variable {d m k r : ℕ} {N : Matrix (Fin k) (Fin d) ℤ} {U : Finset (Z d)}
variable (M : Matrix (Fin m) (Fin d) ℤ) (u : Split N)

def reduced : Matrix (Fin m) (Fin N.rank) ℤ :=
  LinearMap.toMatrix' (M.mulVecLin.comp (u.intEquiv.symm.toLinearMap.comp (LinearMap.inl ℤ _ _)))

def Factors : Prop := ∀ z : Z d, N *ᵥ z = 0 → M *ᵥ z = 0

lemma inverse_factor (h : Factors (N := N) M) (a : Z N.rank) (b : Z (d-N.rank)) :
    M *ᵥ u.intEquiv.symm (a,b) = reduced M u *ᵥ a := by
  have hz : M *ᵥ u.intEquiv.symm (0,b) = 0 := h _ (by rw [u.inverse_factor,Matrix.mulVec_zero])
  have he : (a,b) = (a,0) + (0,b) := by simp
  rw [he,map_add,Matrix.mulVec_add,hz,add_zero,reduced,LinearMap.toMatrix'_mulVec]
  rfl

lemma factor (h : Factors (N := N) M) (z : Z d) :
    M *ᵥ z = reduced M u *ᵥ (u.intEquiv z).1 := by
  simpa only [Prod.mk.eta,u.intEquiv.symm_apply_apply] using
    inverse_factor M u h (u.intEquiv z).1 (u.intEquiv z).2

lemma active_factor (hM : Active M r)
    (ha : ∀ i : Fin d, i.val < r → Pi.single i 1 ∈ U) :
    Factors (N := freq U) M := by
  intro z hz
  apply active_kill hM
  intro i hi
  obtain ⟨j,hj⟩ := row_of_mem (ha i hi)
  have h : (freq U).row j ⬝ᵥ z = 0 := congrFun hz j
  rw [hj] at h
  simpa [dotProduct,Pi.single_apply,ite_mul] using h

def down (x : Ext M) : Ext (reduced M u) × Torus (d-N.rank) :=
  (lift (reduced M u) ((u.realEquiv (rep x.base)).1,x.label),
    torus (u.realEquiv (rep x.base)).2)

def up (y : Ext (reduced M u) × Torus (d-N.rank)) : Ext M :=
  lift M (u.realEquiv.symm (rep y.1.base,rep y.2),y.1.label)

lemma down_lift (h : Factors (N := N) M) (a : RealSpace d) (l : Z m) :
    down M u (lift M (a,l)) =
      (lift (reduced M u) ((u.realEquiv a).1,l),torus (u.realEquiv a).2) := by
  let z := floorTuple a
  have he := congrArg u.realEquiv (split_rep a)
  rw [map_add,real_cast] at he
  rw [down,lift_base,lift_label]
  conv_rhs => rw [← he]
  rw [Prod.fst_add,Prod.snd_add,torus_add,torus_cast,add_zero]
  have hs := lift_shift (reduced M u) (u.realEquiv (rep (torus a))).1
    (l - M *ᵥ z) (u.intEquiv z).1
  rw [← factor M u h,sub_add_cancel] at hs
  exact Prod.ext hs.symm rfl

lemma up_lift (h : Factors (N := N) M) (a : RealSpace N.rank) (b : RealSpace (d-N.rank))
    (l : Z m) : up M u (lift (reduced M u) (a,l),torus b) =
      lift M (u.realEquiv.symm (a,b),l) := by
  have he : (rep (torus a),rep (torus b)) + (Split.cast (floorTuple a),Split.cast (floorTuple b)) =
      (a,b) := Prod.ext (split_rep a) (split_rep b)
  have hs := lift_shift M (u.realEquiv.symm (rep (torus a),rep (torus b)))
    (l - reduced M u *ᵥ floorTuple a) (u.intEquiv.symm (floorTuple a,floorTuple b))
  rw [inverse_factor M u h,sub_add_cancel] at hs
  simp only [up,lift_base,lift_label]
  conv_rhs => rw [← he,map_add,real_cast_symm]
  exact hs.symm

def equiv (h : Factors (N := N) M) : Ext M ≃+ Ext (reduced M u) × Torus (d-N.rank) where
  toFun := down M u
  invFun := up M u
  left_inv := by
    intro x
    rw [down,up_lift M u h,Prod.mk.eta,u.realEquiv.symm_apply_apply,lift_rep]
  right_inv := by
    rintro ⟨x,y⟩
    simp only [up,down_lift M u h,u.realEquiv.apply_symm_apply,lift_rep,torus_rep]
  map_add' := by
    intro x y
    obtain ⟨⟨a,k⟩,rfl⟩ := lift_surjective M x
    obtain ⟨⟨b,l⟩,rfl⟩ := lift_surjective M y
    rw [← map_add,Prod.mk_add_mk,down_lift M u h,down_lift M u h,down_lift M u h,map_add,
      Prod.fst_add,Prod.snd_add,torus_add,Prod.mk_add_mk,← map_add,Prod.mk_add_mk]

lemma equiv_base (h : Factors (N := N) M) (x : Ext M) :
    (((equiv M u h) x).1.base,((equiv M u h) x).2) = u.torusEquiv x.base := rfl

lemma equiv_lift (h : Factors (N := N) M) (a : RealSpace d) (l : Z m) :
    equiv M u h (lift M (a,l)) =
      (lift (reduced M u) ((u.realEquiv a).1,l),torus (u.realEquiv a).2) :=
  down_lift M u h a l

lemma equiv_lift_symm (h : Factors (N := N) M) (a : RealSpace N.rank)
    (b : RealSpace (d-N.rank)) (l : Z m) :
    (equiv M u h).symm (lift (reduced M u) (a,l),torus b) = lift M (u.realEquiv.symm (a,b),l) :=
  up_lift M u h a b l

theorem preserving (h : Factors (N := N) M) :
    MeasurePreserving (equiv M u h) (μ M) ((μ (reduced M u)).prod (haar (d-N.rank))) := by
  let c := Measure.count (α := Z m)
  let shift := fun x : Torus d => reduced M u *ᵥ floorTuple (u.realEquiv (rep x)).1
  let f := fun x : Torus d => fun l : Z m => l - shift x
  have hm : Measurable shift :=
    (measurable_matrix _).comp ((measurable_floorTuple _).comp
      (u.realEquiv.toLinearMap.continuous_of_finiteDimensional.measurable.comp
        (measurable_rep _)).fst)
  have hf : Measurable (Function.uncurry f) := measurable_snd.sub (hm.comp measurable_fst)
  have hs := u.torus_haar.skew_product hf (μc := c) (μd := c)
    (Filter.Eventually.of_forall (fun x => (measurePreserving_sub_right c (shift x)).map_eq))
  have h₁ := hs.comp (measurePreserving_coords M)
  have h₂ := (interchange (haar N.rank) (haar (d-N.rank)) c).comp h₁
  exact ((measurePreserving_mk _).prod (MeasurePreserving.id (haar (d-N.rank)))).comp h₂

theorem preserving_symm (h : Factors (N := N) M) :
    MeasurePreserving (equiv M u h).symm ((μ (reduced M u)).prod (haar (d-N.rank))) (μ M) := by
  have hc := u.realEquiv.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hi : Measurable (equiv M u h).symm :=
    (measurable_lift M).comp ((hc.comp
      (((measurable_rep _).comp ((measurable_base _).comp measurable_fst)).prodMk
        ((measurable_rep _).comp measurable_snd))).prodMk ((measurable_label _).comp measurable_fst))
  let e : Ext M ≃ᵐ Ext (reduced M u) × Torus (d-N.rank) :=
    ⟨(equiv M u h).toEquiv,(preserving M u h).measurable,hi⟩
  exact MeasurePreserving.symm e (preserving M u h)

lemma kernel_coord (u : Split (freq U)) {i : Fin d} (hi : Pi.single i 1 ∈ U)
    (b : RealSpace (d-(freq U).rank)) :
    u.realEquiv.symm (0,b) i = 0 := by
  obtain ⟨j,hj⟩ := row_of_mem hi
  let a := u.realEquiv.symm (0,b)
  have h : Twist.dot ((freq U).row j) a = 0 := congrFun (u.real_kernel b) j
  rw [hj,Twist.dot] at h
  simp [Pi.single_apply,ite_mul] at h
  exact h

theorem kernel (u : Split (freq U)) (hM : Active M r)
    (ha : ∀ i : Fin d, i.val < r → Pi.single i 1 ∈ U) (t : Torus (d-(freq U).rank)) :
    (equiv M u (active_factor M hM ha)).symm (0,t) = mk M (u.kernelTorus t) 0 := by
  let b := u.realEquiv.symm (0,rep t)
  have hz : M *ᵥ floorTuple b = 0 := by
    apply active_kill hM
    intro i hi
    simp only [floorTuple,b,kernel_coord u (ha i hi),Int.floor_zero]
  change lift M (u.realEquiv.symm (rep (0 : Torus (freq U).rank),rep t),0) = _
  rw [rep_zero]
  apply Ext.ext
  · rw [lift_base,mk_base]
    exact (u.kernel_real t).symm
  · rw [lift_label,mk_label,hz,sub_zero]

#print axioms active_factor
#print axioms equiv_lift
#print axioms preserving
#print axioms preserving_symm
#print axioms kernel
end Cyclic.Sharp.Thick.Product
end
