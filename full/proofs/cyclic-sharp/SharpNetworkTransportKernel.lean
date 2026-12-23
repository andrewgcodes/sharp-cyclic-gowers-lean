import SharpNetworkTransportExt

/-! Enlarge the set in the original coordinates, pulling back only the
new frequencies and the first active coordinate vectors. Their vanishing
holds on the real kernel, before reducing modulo the lattice. -/

noncomputable section
namespace Cyclic.Sharp.Thick.Transport
open Finset MeasureTheory Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r s : ℕ} {M N : Matrix (Fin m) (Fin d) ℤ}

open UnitAddTorus
variable {U W : Finset (Z d)}

lemma factors (h : ∀ i, M.row i ∈ U) : Product.Factors (N := freq U) M := by
  intro z hz
  funext i
  obtain ⟨j,hj⟩ := row_of_mem (h i)
  change M.row i ⬝ᵥ z = 0
  rw [← hj]
  exact congrFun hz j

lemma kernel_lift (u : Split (freq U)) (h : Product.Factors (N := freq U) M)
    (t : Torus (d-(freq U).rank)) :
    (Product.equiv M u h).symm (0,t) = lift M (u.realEquiv.symm (0,rep t),0) := by
  change lift M (u.realEquiv.symm (rep (0 : Torus (freq U).rank),rep t),0) = _
  rw [rep_zero]

namespace Change
variable (L : Change M N)

def enlarge (V W : Finset (Z d)) : Finset (Z d) :=
  V ∪ rows M ∪ (W ∪ axes d M.rank).image L.pull

theorem enlarge_rank (V W : Finset (Z d)) :
    (freq (L.enlarge V W)).rank ≤ rank V + M.rank + (rank W + M.rank) := by
  rw [freq_rank,enlarge]
  exact (rank_union_le _ _).trans (Nat.add_le_add
    ((rank_union_le _ _).trans_eq (by rw [rows_rank]))
    ((L.pull_rank _).trans ((rank_union_le _ _).trans (Nat.add_le_add_left (axes_rank _ _) _))))

variable (u : Split (freq U))

def kernelMap : Torus (d-(freq U).rank) →+ Torus d := L.torMap.comp u.kernelTorus

lemma measurable_kernelMap : Measurable (L.kernelMap u) :=
  L.torMap_measurable.comp u.measurable_kernelTorus

lemma kernelMap_eq (t : Torus (d-(freq U).rank)) :
    L.kernelMap u t = torus (L.realMap (u.realEquiv.symm (0,rep t))) := by
  change L.torMap (u.torusEquiv.symm (0,t)) = _
  rw [u.kernel_real,L.torMap_real]

lemma kernel_dot {w : Z d} (hw : L.pull w ∈ U) (v : RealSpace (d-(freq U).rank)) :
    Twist.dot w (L.realMap (u.realEquiv.symm (0,v))) = 0 := by
  obtain ⟨j,hj⟩ := row_of_mem hw
  rw [L.pull_dot,← hj]
  exact congrFun (u.real_kernel v) j

lemma kernel_kills {w : Z d} (hw : L.pull w ∈ U) (t : Torus (d-(freq U).rank)) :
    mFourier w (L.kernelMap u t) = 1 := by
  rw [L.kernelMap_eq,Twist.mFourier_dot,L.kernel_dot u hw,Twist.phase_zero]

lemma kernel_axis {i : Fin d} (hi : L.pull (Pi.single i 1) ∈ U)
    (v : RealSpace (d-(freq U).rank)) : L.realMap (u.realEquiv.symm (0,v)) i = 0 := by
  have h := L.kernel_dot u hi v
  simpa [Twist.dot,Pi.single_apply,ite_mul] using h

lemma kernel_zero {i : Fin d} (hi : L.pull (Pi.single i 1) ∈ U)
    (t : Torus (d-(freq U).rank)) : L.kernelMap u t i = 0 := by
  rw [L.kernelMap_eq]
  simp [torus,L.kernel_axis u hi]

theorem equiv_kernel (hN : Active N r) (ha : ∀ i : Fin d, i.val < r →
    L.pull (Pi.single i 1) ∈ U) (t : Torus (d-(freq U).rank)) :
    L.equiv (lift M (u.realEquiv.symm (0,rep t),0)) = Ext.mk N (L.kernelMap u t) 0 := by
  let b := L.realMap (u.realEquiv.symm (0,rep t))
  have hz : N *ᵥ floorTuple b = 0 := by
    apply active_kill hN
    intro i hi
    simp only [floorTuple,b,L.kernel_axis u (ha i hi),Int.floor_zero]
  rw [L.equiv_lift,L.kernelMap_eq]
  apply Ext.ext
  · rfl
  · rw [lift_label,mk_label,hz,sub_zero]

#print axioms enlarge_rank
#print axioms equiv_kernel
end Change
end Cyclic.Sharp.Thick.Transport
end
