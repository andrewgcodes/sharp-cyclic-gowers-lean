import SharpDescentCoverShift
import SharpDescentCube

/-! A fixed change of real lift of the base of a three-face has no
effect on its alternating adjustment. The extra phase has degree two,
and the indicator of the face has degree one. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open Cyclic.Sharp.Star (Param)
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

lemma face_set (i : Fin 4) :
    (univ.erase i).powerset = univ.filter (fun w : Vtx => i ∉ w) := by
  ext w
  rw [mem_powerset,mem_filter]
  refine ⟨fun h => ⟨mem_univ _,fun hi => notMem_erase _ _ (h hi)⟩,?_⟩
  intro hw j hj
  exact mem_erase.mpr ⟨by rintro rfl; exact hw.2 hj,mem_univ _⟩

lemma face_cancel (i : Fin 4) {g : Vtx → ℝ} (h : BoolPoly 2 g) :
    ∏ w ∈ (univ.erase i).powerset, Gowers.twist w.card (Gowers.e (g w)) = 1 := by
  have hm : BoolPoly 1 (mono ({i} : Vtx)) := by
    simpa only [one_mul] using BoolPoly.term ({i} : Vtx) (k := 1) (by simp) 1
  have hp : BoolPoly 3 (fun w => (1 - mono {i} w) * g w) :=
    ((BoolPoly.const 1).sub hm).mul h
  rw [face_set,prod_filter]
  refine Eq.trans ?_ (Lower.cubic_cancel hp)
  apply prod_congr rfl
  intro w _
  by_cases hi : i ∈ w
  · simp [mono,hi,Gowers.e]
  · simp [mono,hi]

variable {d : ℕ} (G : Model d) (χ : Z (count G 3))

lemma face_shift (i : Fin 4) (x : Cover G) (h : Fin 4 → Cover G)
    (n : Z (count G 1)) :
    Gowers.face i (Reflect.same (adjustment G χ)) h (x + shiftVector G χ n) =
    Gowers.face i (Reflect.same (adjustment G χ)) h x := by
  have he (w : Vtx) : Gowers.vertex h (x + shiftVector G χ n) w =
      Coord.affine x h w + shiftVector G χ n := by
    unfold Gowers.vertex Coord.affine
    abel
  simp only [Gowers.face,Reflect.same,he,adjustment_shift,Gowers.twist_mul,prod_mul_distrib]
  rw [face_cancel i (modePhase_degree G χ n x h),one_mul]
  rfl

lemma face_section_add (i : Fin 4) (x y : Extension G χ) (h : Fin 4 → Cover G) :
    Gowers.face i (Reflect.same (adjustment G χ)) h (Ext.sectionRep x + Ext.sectionRep y) =
    Gowers.face i (Reflect.same (adjustment G χ)) h (Ext.sectionRep (x+y)) := by
  have he : Ext.sectionRep x + Ext.sectionRep y = Ext.sectionRep (x+y) +
      shiftVector G χ (Ext.carry x.base y.base) := by
    rw [Ext.section_add]
    exact (sub_add_cancel _ _).symm
  rw [he,face_shift]

def facePhase (i : Fin 4) (u : Euclid.Four (Extension G χ)) : ℂ :=
  Gowers.face i (Reflect.same (adjustment G χ))
    (fun j => Ext.sectionRep (Reflect.fill i 0 u.2 j)) (Ext.sectionRep u.1)

lemma facePhase_unit (i : Fin 4) (u : Euclid.Four (Extension G χ)) :
    ‖facePhase G χ i u‖ = 1 := by
  simp only [facePhase,Gowers.face,Reflect.same,norm_prod,Gowers.norm_twist,adjustment_norm,
    prod_const_one]

lemma facePhase_meas (i : Fin 4) : Measurable (facePhase G χ i) := by
  let p := Ext.measurable_sectionRep (M G χ)
  unfold facePhase Gowers.face
  apply Finset.measurable_fun_prod
  intro w _
  have he := (adjustment_measurable G χ).comp ((p.comp (measurable_fst :
    Measurable (Prod.fst : Euclid.Four (Extension G χ) → Extension G χ))).add
    (w.measurable_fun_sum fun j _ => p.comp ((Reflect.measurable_fill i 0 j).comp measurable_snd)))
  unfold Gowers.twist
  split
  · exact he
  · exact Complex.continuous_conj.measurable.comp he

lemma phase_split (i : Fin 4) (z : Param (Extension G χ)) :
    coverPhase G χ z = facePhase G χ i (z.1,Reflect.others i z) *
      conj (facePhase G χ i (z.1 + Reflect.dirs z i,Reflect.others i z)) := by
  let h := fun j => Ext.sectionRep (Reflect.fill i 0 (Reflect.others i z) j)
  have hu : (fun j => Ext.sectionRep (Reflect.dirs z j)) =
      Function.update h i (Ext.sectionRep (Reflect.dirs z i)) := by
    funext j
    by_cases e : j = i
    · subst j; rw [Function.update_self]
    rw [Function.update_of_ne e]
    have hv := congrFun (Reflect.fill_zero i z) j
    rw [Function.update_of_ne e] at hv
    exact congrArg Ext.sectionRep hv.symm
  rw [coverPhase,hu,Gowers.cube_split]
  exact congrArg (fun t => Gowers.face i (Reflect.same (adjustment G χ)) h (Ext.sectionRep z.1) * conj t)
    (face_section_add G χ i z.1 (Reflect.dirs z i) h)

theorem coverPhase_valid : Reflect.Phase (coverPhase G χ) := by
  refine ⟨?_,?_,fun i => ⟨_,facePhase_meas G χ i,facePhase_unit G χ i,phase_split G χ i⟩⟩
  · unfold coverPhase Gowers.cube
    apply Finset.measurable_fun_prod
    intro w _
    let p := Ext.measurable_sectionRep (M G χ)
    have he := (adjustment_measurable G χ).comp ((p.comp (measurable_fst :
      Measurable (Prod.fst : Param (Extension G χ) → Extension G χ))).add
      (w.measurable_fun_sum fun j _ => p.comp (Reflect.measurable_dir j)))
    unfold Gowers.twist
    split
    · exact he
    · exact Complex.continuous_conj.measurable.comp he
  · intro z
    simp only [coverPhase,Gowers.cube,Reflect.same,norm_prod,Gowers.norm_twist,
      adjustment_norm,prod_const_one]

#print axioms face_cancel
#print axioms phase_split
#print axioms coverPhase_valid

end Cyclic.Sharp.Vertical
