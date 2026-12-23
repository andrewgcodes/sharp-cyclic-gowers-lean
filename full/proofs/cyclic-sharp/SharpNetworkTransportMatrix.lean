import SharpNetworkTransportDefs
import SharpDenomRank

/-! Put all nonzero columns in the first rank-many slots by an integral
coordinate change. Its transpose pulls back horizontal frequencies. -/

noncomputable section
namespace Cyclic.Sharp.Thick.Transport
open Finset MeasureTheory Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r s : ℕ} {M N : Matrix (Fin m) (Fin d) ℤ}

structure Change (M N : Matrix (Fin m) (Fin d) ℤ) where
  lin : Z d ≃ₗ[ℤ] Z d
  compat : ∀ z, N *ᵥ lin z = M *ᵥ z

private def halves (r s : ℕ) : Z (r+s) ≃ₗ[ℤ] Z r × Z s where
  toFun z := (fun i => z (Fin.castAdd s i),fun i => z (Fin.natAdd r i))
  invFun z := Fin.append z.1 z.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv z := Prod.ext (funext (Fin.append_left z.1 z.2)) (funext (Fin.append_right z.1 z.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma halves_of_eq (he : d = r+s) :
    ∃ e : Z d ≃ₗ[ℤ] Z r × Z s, ∀ j : Fin d, r ≤ j.val → (e (Pi.single j 1)).1 = 0 := by
  subst d
  refine ⟨halves r s,?_⟩
  intro j hj
  funext i
  have h : Fin.castAdd s i ≠ j := fun h => by
    subst j
    exact (not_le.mpr i.isLt) hj
  exact Pi.single_eq_of_ne h _

theorem padding (M : Matrix (Fin m) (Fin d) ℤ) :
    ∃ N : Matrix (Fin m) (Fin d) ℤ, Active N M.rank ∧ Nonempty (Change M N) := by
  have hr := M.rank_le_card_width.trans_eq (Fintype.card_fin d)
  obtain ⟨e,he⟩ := halves_of_eq (Nat.add_sub_of_le hr).symm
  let u := Split.choose M
  let L := u.intEquiv.trans e.symm
  let N := LinearMap.toMatrix' (M.mulVecLin.comp L.symm.toLinearMap)
  have h (z : Z d) : N *ᵥ z = M *ᵥ (L.symm z) := LinearMap.toMatrix'_mulVec _ _
  refine ⟨N,?_,⟨L,fun z => by rw [h,L.symm_apply_apply]⟩⟩
  intro i j hj
  have hz : N *ᵥ Pi.single j 1 = 0 := by
    rw [h,u.kernel]
    change (u.intEquiv (u.intEquiv.symm (e (Pi.single j 1)))).1 = _
    rw [u.intEquiv.apply_symm_apply,he j hj]
  rw [Matrix.mulVec_single_one] at hz
  exact congrFun hz i

def rows (M : Matrix (Fin m) (Fin d) ℤ) : Finset (Z d) := univ.image M.row

lemma rows_rank (M : Matrix (Fin m) (Fin d) ℤ) : rank (rows M) = M.rank := by
  rw [← Ext.rank_rat,Matrix.rank_eq_finrank_span_row,rank,rows,coe_image,coe_univ,
    Set.image_univ,← Set.range_comp]
  rfl

namespace Change
variable (L : Change M N)

def rev : Change N M where
  lin := L.lin.symm
  compat z := by rw [← L.compat,L.lin.apply_symm_apply]

def realMap : RealSpace d →ₗ[ℝ] RealSpace d := extend L.lin.toLinearMap

lemma real_cast (z : Z d) : L.realMap (Split.cast z) = Split.cast (L.lin z) :=
  extend_cast _ _

@[simp] lemma real_inverse (x : RealSpace d) : L.rev.realMap (L.realMap x) = x := by
  have h : L.rev.realMap.comp L.realMap = LinearMap.id := by
    apply lattice_unique
    intro z
    rw [LinearMap.comp_apply,real_cast,real_cast,rev,L.lin.symm_apply_apply]
    rfl
  exact LinearMap.congr_fun h x

def pull : Z d →+ Z d := Denom.integral (LinearMap.toMatrix' L.lin.toLinearMap)ᵀ

lemma pull_rank (W : Finset (Z d)) : rank (W.image L.pull) ≤ rank W :=
  Denom.rank_image _ _

lemma pull_dot (k : Z d) (x : RealSpace d) : Twist.dot k (L.realMap x) = Twist.dot (L.pull k) x := by
  let A := LinearMap.toMatrix' L.lin.toLinearMap
  change Split.cast k ⬝ᵥ (A.map (fun z => (z : ℝ))) *ᵥ x = Split.cast (Aᵀ *ᵥ k) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← matrix_cast,Matrix.transpose_map,Matrix.mulVec_transpose]

#print axioms pull_dot
end Change
#print axioms padding
#print axioms rows_rank
end Cyclic.Sharp.Thick.Transport
end
