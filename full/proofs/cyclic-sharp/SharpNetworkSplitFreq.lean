import SharpNetworkSplitTorus
import SharpGowersTwistCube

/-! Annihilation of a finite list of frequencies on the split kernel torus. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

open UnitAddTorus

def kernelTorus : Torus (d-M.rank) →+ Torus d :=
  AddMonoidHom.mk' (fun v => u.torusEquiv.symm (0,v)) (by
    intro x y
    rw [← map_add]
    simp)

theorem measurable_kernelTorus : Measurable u.kernelTorus :=
  u.measurable_torusEquiv_symm.comp (measurable_const.prodMk measurable_id)

theorem injective_kernelTorus : Function.Injective u.kernelTorus :=
  fun _ _ h => congrArg Prod.snd (u.torusEquiv.symm.injective h)

lemma kernel_real (v : Torus (d-M.rank)) :
    u.torusEquiv.symm (0,v) = Ext.torus (u.realEquiv.symm (0,Ext.rep v)) := by
  rw [← u.torus_real_symm,Ext.torus_zero,Ext.torus_rep]

def freq (W : Finset (Z d)) : Matrix (Fin W.card) (Fin d) ℤ :=
  Matrix.of fun i => (W.equivFin.symm i).val

lemma row_of_mem {W : Finset (Z d)} {k : Z d} (hk : k ∈ W) :
    ∃ i : Fin W.card, (freq W).row i = k := by
  refine ⟨W.equivFin ⟨k,hk⟩,?_⟩
  change (W.equivFin.symm (W.equivFin ⟨k,hk⟩)).val = k
  rw [Equiv.symm_apply_apply]

lemma freq_rank (W : Finset (Z d)) : (freq W).rank = rank W := by
  rw [← Ext.rank_rat,Matrix.rank_eq_finrank_span_row,rank]
  have he : Set.range ((freq W).map (fun z => (z:ℚ))).row = rat '' (W : Set (Z d)) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(W.equivFin.symm i).property,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨i,rfl⟩ := row_of_mem hk
      exact ⟨i,rfl⟩
  rw [he]

lemma kills_row (i : Fin m) (v : Torus (d-M.rank)) :
    mFourier (M.row i) (u.torusEquiv.symm (0,v)) = 1 := by
  rw [kernel_real,Twist.mFourier_dot]
  have h : Twist.dot (M.row i) (u.realEquiv.symm (0,Ext.rep v)) = 0 :=
    congrFun (u.real_kernel (Ext.rep v)) i
  rw [h,Twist.phase_zero]

theorem kills {W : Finset (Z d)} (u : Split (freq W)) {k : Z d} (hk : k ∈ W)
    (v : Torus (d-(freq W).rank)) : mFourier k (u.torusEquiv.symm (0,v)) = 1 := by
  obtain ⟨i,rfl⟩ := row_of_mem hk
  exact u.kills_row i v

theorem kills_coord {W : Finset (Z d)} (u : Split (freq W)) {i : Fin d}
    (hi : Pi.single i 1 ∈ W) (v : Torus (d-(freq W).rank)) :
    u.kernelTorus v i = 0 := by
  obtain ⟨j,hj⟩ := row_of_mem hi
  let a := u.realEquiv.symm (0,Ext.rep v)
  have h : Twist.dot ((freq W).row j) a = 0 := congrFun (u.real_kernel (Ext.rep v)) j
  rw [hj,Twist.dot] at h
  simp [Pi.single_apply,ite_mul] at h
  change (u.torusEquiv.symm (0,v)) i = 0
  rw [kernel_real]
  change (↑(a i) : UnitAddCircle) = 0
  simp [h]

#print axioms freq_rank
#print axioms kills
#print axioms kills_coord

end Split
end Cyclic.Sharp
end
