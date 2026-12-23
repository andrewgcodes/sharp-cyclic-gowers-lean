import SharpNetworkModeDefs
import SharpDenomVerticalRational
import SharpDenomNilSelect

/-! The passive axes of an integral splitting give a rational basis of
the action kernel. In this basis the difference matrix, with the sign
coming from automorphy, represents the alternating map into the dual. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

open Module

abbrev PassiveIndex := Fin (count G 1 - (M G χ).rank)

lemma real_rat {k : ℕ} (x : Z k) : realQ (rat x) = realZ x := by
  funext i
  simp only [realQ,rat,realZ,Rat.cast_intCast]

def axisQ (i : PassiveIndex G χ) : (Mrat G χ).ker :=
  ⟨rat (lattice G χ U (Pi.single i 1)),by
    rw [← realQ_kernel,real_rat,cast_lattice]
    exact in_kernel _ _ _ _⟩

lemma real_axisQ (i : PassiveIndex G χ) :
    realQ (axisQ G χ U i).val = inclusion G χ U (axis i 1) := by
  rw [axisQ,real_rat,cast_lattice,cast_axis]

lemma axisQ_independent : LinearIndependent ℚ (axisQ G χ U) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have he : ∑ j, (f j:ℝ) • inclusion G χ U (axis j 1) = 0 := by
    funext k
    have h := congrArg (fun x : (Mrat G χ).ker => ((x.val k:ℚ):ℝ)) hf
    rw [Submodule.coe_sum] at h
    simp only [← real_axisQ,realQ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply]
    simpa only [Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,Submodule.coe_zero,Pi.zero_apply,Rat.cast_sum,Rat.cast_mul,
      Rat.cast_zero] using h
  rw [show (fun j => (f j:ℝ) • inclusion G χ U (axis j 1)) =
      (fun j => inclusion G χ U ((f j:ℝ) • axis j 1)) by funext j; rw [map_smul],
    ← map_sum] at he
  have he' := inclusion_inj G χ U (he.trans (map_zero _).symm)
  have h := congrFun he' i
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_zero,mul_one,
    sum_ite_eq,mem_univ,if_true,Pi.zero_apply,Rat.cast_eq_zero] using h

lemma axisQ_span : ⊤ ≤ Submodule.span ℚ (Set.range (axisQ G χ U)) := by
  apply ge_of_eq
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (axisQ_independent G χ U),Fintype.card_fin]
  have h := (Mrat G χ).finrank_range_add_finrank_ker
  rw [Mrat_rank,finrank_fin_fun] at h
  exact (congrArg (fun n => n-(M G χ).rank) h).symm.trans (Nat.add_sub_cancel_left _ _)

def basisQ : Basis (PassiveIndex G χ) ℚ (Mrat G χ).ker :=
  Basis.mk (axisQ_independent G χ U) (axisQ_span G χ U)

lemma real_basisQ (i : PassiveIndex G χ) :
    realQ (basisQ G χ U i).val = inclusion G χ U (axis i 1) := by
  rw [basisQ,Basis.mk_apply,real_axisQ]

lemma pairing_sub {k : ℕ} (l l' : Z k) (x : Vec k) :
    pairing (l-l') x = pairing l x - pairing l' x := by
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Int.cast_sub,
    sub_mul,sum_sub_distrib]

theorem matrix_diff (l l' : Label G) :
    (twistMatrix G χ U l - twistMatrix G χ U l').map (fun z => (z:ℚ)) =
      LinearMap.toMatrix (basisQ G χ U) (basisQ G χ U).dualBasis
        ((form G (rat (l-l'))).restrict (Mrat G χ).ker) := by
  ext i j
  rw [Matrix.map_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr]
  change _ = form G (rat (l-l')) (basisQ G χ U j).val (basisQ G χ U i).val
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_intCast,Matrix.sub_apply,Int.cast_sub,twist_entry,twist_entry,
    form_real,real_basisQ,real_basisQ,real_rat]
  change _ = pairing (l-l') (B G (inclusion G χ U (axis j 1)) (inclusion G χ U (axis i 1)))
  rw [C_skew,map_neg,pairing_sub,skew,skew]
  ring

theorem rank_diff (l l' : Label G) :
    (twistMatrix G χ U l - twistMatrix G χ U l').rank =
      Nil.rankOn (Mrat G χ).ker (form G (rat (l-l'))) := by
  rw [← Ext.rank_rat,matrix_diff,Matrix.rank_eq_finrank_range_toLin _
    (basisQ G χ U).dualBasis (basisQ G χ U),Matrix.toLin_toMatrix]
  rfl

#print axioms axisQ_independent
#print axioms matrix_diff
#print axioms rank_diff

end Cyclic.Sharp.Vertical.Mode
end
