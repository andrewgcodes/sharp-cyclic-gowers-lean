import SharpNetworkPairConditions

/-! Slice a four-dimensional affine cube at any one of its directions.
Integration in the three residual directions uses exactly the same order
as the individual twisted cube mean. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

namespace Reflection

lemma face_index (i : Fin 4) :
    (univ.erase i).powerset = univ.map (mapEmbedding i.succAboveEmb).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_map.mp hw
    apply mem_powerset.mpr
    intro j hj
    obtain ⟨l,_,rfl⟩ := mem_map.mp hj
    exact mem_erase.mpr ⟨Fin.succAbove_ne _ _,mem_univ _⟩
  · rw [card_map,card_univ,Fintype.card_finset,Fintype.card_fin,card_powerset,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

lemma face_value (H : Family4 d) (i : Fin 4) (h : Fin 3 → Torus d) (t : Torus d) (x : Vec d) :
    Gowers.face i H (fun j => Ext.rep (fill i t h j)) x =
      Gowers.cube (lowerFace H i) (fun j => Ext.rep (h j)) x := by
  rw [Gowers.face,face_index,prod_map,Gowers.cube]
  apply prod_congr rfl
  intro w _
  change Gowers.twist (w.map i.succAboveEmb).card (H (w.map i.succAboveEmb)
    (Gowers.vertex (fun j => Ext.rep (fill i t h j)) x (w.map i.succAboveEmb))) = _
  rw [card_map,Gowers.vertex,sum_map]
  simp only [Fin.succAboveEmb_apply,fill,Fin.insertNth_apply_succAbove]
  rfl

lemma split_value (H : Family4 d) (i : Fin 4) (h : Fin 3 → Torus d) (t : Torus d) (x : Vec d) :
    Gowers.cube H (fun j => Ext.rep (fill i t h j)) x =
      Gowers.cube (paired (lowerFace H i) (upperFace H i) (Ext.rep t))
        (fun j => Ext.rep (h j)) x := by
  let v := fun j => Ext.rep (fill i t h j)
  have he := Gowers.cube_split H v i x (v i)
  rw [Function.update_eq_self] at he
  rw [he]
  unfold v
  rw [face_value,face_value]
  have h₁ : fill i t h i = t := Fin.insertNth_apply_same (α := fun _ => Torus d) _ _ _
  rw [h₁,Gowers.cube,Gowers.cube,Gowers.cube,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  rw [paired,Gowers.twist_mul,Gowers.twist_conj,Gowers.vertex,Gowers.vertex,
    add_right_comm x (Ext.rep t)]
  rfl

end Reflection
open Reflection

theorem slice (H : Family4 d) (i : Fin 4)
    (hm : ∀ w, Measurable (H w)) (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖H w x‖ ≤ C) :
    mean4 H = ∫ t, mixedMean (paired (lowerFace H i) (upperFace H i) (Ext.rep t)) ∂haar d := by
  have hf : Regular (lowerFace H i) := ⟨fun _ => hm _,fun _ => hb _⟩
  have hg : Regular (upperFace H i) := ⟨fun _ => hm _,fun _ => hb _⟩
  change (∫ h, innerMean H h ∂steps 4 d) = _
  rw [split_first i _ (inner_integrable hm hb)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [mixed_eq (regular_pair hf hg _)]
  exact integral_congr_ae (Eventually.of_forall fun h =>
    integral_congr_ae (Eventually.of_forall fun x => split_value H i h t (Ext.rep x)))

#print axioms Reflection.split_value
#print axioms slice
#print axioms paired_conditions
#print axioms paired_CS

end Cyclic.Sharp.Twist
end
