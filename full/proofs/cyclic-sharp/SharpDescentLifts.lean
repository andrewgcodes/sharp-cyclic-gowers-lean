import SharpDescentTriangular
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Every target torus element has a lift of norm at most the number of
independent characters times its norm. No size bound on the lattice or
its generators is used here. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open Finset Module
set_option autoImplicit false

variable {d e : ℕ} {M : Submodule ℤ (Z d)} {S : Finset (Fin d)}

def project (v : Fin e → Z d) : Torus d →+ Torus e :=
  AddMonoidHom.mk' (coord v) (by
    intro x y
    funext i
    simp only [coord,Pi.add_apply,smul_add,sum_add_distrib])

lemma project_cont (v : Fin e → Z d) : Continuous (project v) :=
  continuous_pi (fun i => continuous_finsetSum univ
    (fun j _ => (continuous_apply j).zsmul (v i j)))

lemma closest (x : UnitAddCircle) : ∃ t : ℝ, (t:UnitAddCircle) = x ∧ |t| = ‖x‖ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r - round r,?_,?_⟩
  · have he : ((round r:ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨round r,by rw [zsmul_eq_mul,mul_one]⟩
    rw [AddCircle.coe_sub,he,sub_zero]
  · change |r-(round r:ℝ)| = ‖(r:UnitAddCircle)‖
    rw [AddCircle.norm_eq,inv_one,one_mul,mul_one]

def realLift (B : Frame M S e) (y : Fin e → ℝ) (k : Fin d) : ℝ :=
  ∑ i, (B.col i k:ℝ) * y i

lemma realLift_eq (B : Frame M S e) (y : Fin e → ℝ) (i : Fin e) :
    ∑ k, (B.row i k:ℝ) * realLift B y k = y i := by
  simp only [realLift,mul_sum,← mul_assoc]
  rw [sum_comm]
  have he (j : Fin e) : ∑ k, (B.row i k:ℝ) * (B.col j k:ℝ) =
      if i = j then (1:ℝ) else 0 := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (B.dual i j)
    change ((∑ k, (B.row i k:ℚ) * B.col j k : ℚ) : ℝ) = _ at h
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,apply_ite Rat.cast,
      Rat.cast_one,Rat.cast_zero] using h
  simp only [← sum_mul,he,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

lemma realLift_bound (B : Frame M S e) (y : Fin e → ℝ) (k : Fin d) :
    |realLift B y k| ≤ e * ‖y‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (i : Fin e) : |(B.col i k:ℝ) * y i| ≤ ‖y‖ := by
    rw [abs_mul]
    have hb : |(B.col i k:ℝ)| ≤ 1 := by exact_mod_cast B.bound i k
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm y i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

theorem Frame.lift (B : Frame M S e) (y : Torus e) :
    ∃ x : Torus d, project B.row x = y ∧ ‖x‖ ≤ e * ‖y‖ := by
  choose t ht hn using fun i => closest (y i)
  have ht' : ‖t‖ ≤ ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs,hn]
    exact norm_le_pi_norm y i
  let π : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  refine ⟨fun k => π (realLift B t k),?_,?_⟩
  · funext i
    change (∑ k, B.row i k • π (realLift B t k)) = y i
    simp only [← map_zsmul,← map_sum,zsmul_eq_mul,realLift_eq]
    exact ht i
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    have he : ‖π (realLift B t k)‖ ≤ ‖realLift B t k‖ :=
      QuotientAddGroup.norm_mk_le_norm
    rw [Real.norm_eq_abs] at he
    exact he.trans ((realLift_bound B t k).trans (mul_le_mul_of_nonneg_left ht'
      (Nat.cast_nonneg _)))

#print axioms realLift_eq
#print axioms Frame.lift

end Cyclic.Sharp.Readout
