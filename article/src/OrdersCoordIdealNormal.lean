import OrdersCoordLogNormal

/-! Equivalence of the congruence definition of an ideal with
normality of the corresponding subgroup in the original coordinates. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Filter
open scoped Topology
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

variable {W : Submodule ℚ (VecQ d)}

theorem ideal_of_normal (K : Subgroup G.Point) (hn : K.Normal)
    (hK : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) : G.ideal W := by
  intro x x' y y' hxx hyy
  rw [← G.logCoset_eq_iff K hK,G.logCoset_mul,G.logCoset_mul,
    G.logCoset_eq_of_sub K hK hxx,G.logCoset_eq_of_sub K hK hyy]

def expSubgroup (U : Submodule ℝ (Vec d))
    (hm : ∀ x ∈ U, ∀ y ∈ U, G.logMul x y ∈ U) : Subgroup G.Point where
  carrier := {x | G.log (G.ofVec.symm x) ∈ U}
  one_mem' := by change G.log 0 ∈ U; simp
  mul_mem' := by
    intro x y hx hy
    change G.log (G.mul (G.ofVec.symm x) (G.ofVec.symm y)) ∈ U
    rw [G.log_mul]
    exact hm _ hx _ hy
  inv_mem' := by
    intro x hx
    change G.log (G.inv (G.ofVec.symm x)) ∈ U
    rw [G.log_inv]
    exact U.neg_mem hx

lemma expSubgroup_mem (U : Submodule ℝ (Vec d))
    (hm : ∀ x ∈ U, ∀ y ∈ U, G.logMul x y ∈ U) (x : Vec d) :
    G.ofVec x ∈ G.expSubgroup U hm ↔ G.log x ∈ U := Iff.rfl

lemma expSubgroup_normal (U : Submodule ℝ (Vec d))
    (hm : ∀ x ∈ U, ∀ y ∈ U, G.logMul x y ∈ U)
    (hn : ∀ x y, y ∈ U → G.logMul (G.logMul x y) (-x) ∈ U) :
    (G.expSubgroup U hm).Normal where
  conj_mem := by
    intro y hy x
    change G.log (G.mul (G.mul (G.ofVec.symm x) (G.ofVec.symm y)) (G.inv (G.ofVec.symm x))) ∈ U
    rw [G.log_mul,G.log_mul,G.log_inv]
    exact hn _ _ hy

theorem ideal_of_conj (hm : ∀ x ∈ realSpace W, ∀ y ∈ realSpace W, G.logMul x y ∈ realSpace W)
    (hn : ∀ x y, y ∈ realSpace W → G.logMul (G.logMul x y) (-x) ∈ realSpace W) :
    G.ideal W :=
  G.ideal_of_normal _ (G.expSubgroup_normal _ hm hn) (G.expSubgroup_mem _ hm)

lemma logSubgroup_closed {K : Subgroup G.Point}
    (hK : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) : IsClosed (K : Set G.Point) := by
  change IsClosed {x : Vec d | G.ofVec x ∈ K}
  simpa only [hK] using
    (show IsClosed {x : Vec d | G.log x ∈ realSpace W} from
      (realSpace W).closed_of_finiteDimensional.preimage G.smooth_log.continuous)

lemma logSubgroup_connected {K : Subgroup G.Point}
    (hK : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) : IsConnected (K : Set G.Point) := by
  have he : G.exp '' (realSpace W : Set (Vec d)) = {x | G.ofVec x ∈ K} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hK (G.exp y)).mpr (by rwa [G.log_exp])
    exact fun hx => ⟨G.log x,(hK x).mp hx,G.exp_log _⟩
  change IsConnected {x | G.ofVec x ∈ K}
  rw [← he]
  exact ((realSpace W).convex.isConnected ⟨0,(realSpace W).zero_mem⟩).image _
    G.smooth_exp.continuous.continuousOn

namespace ideal
variable {G} (h : G.ideal W)
include h

lemma mul_mem (x : Vec d) (hx : x ∈ realSpace W) (y : Vec d) (hy : y ∈ realSpace W) :
    G.logMul x y ∈ realSpace W := by
  simpa only [logMul_zero,sub_zero] using
    h x 0 y 0 (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hy)

lemma conj_mem (x y : Vec d) (hy : y ∈ realSpace W) :
    G.logMul (G.logMul x y) (-x) ∈ realSpace W := by
  have hxy := h x x y 0 (by simp) (by simpa only [sub_zero] using hy)
  rw [G.logMul_zero] at hxy
  simpa only [logMul_neg,sub_zero] using h (G.logMul x y) x (-x) (-x) hxy (by simp)

def subgroup (h : G.ideal W) : Subgroup G.Point := G.expSubgroup (realSpace W) h.mul_mem

lemma mem_subgroup (x : Vec d) : G.ofVec x ∈ h.subgroup ↔ G.log x ∈ realSpace W := Iff.rfl

theorem normal : h.subgroup.Normal := G.expSubgroup_normal _ h.mul_mem h.conj_mem

theorem closed : IsClosed (h.subgroup : Set G.Point) := G.logSubgroup_closed h.mem_subgroup

theorem connected : IsConnected (h.subgroup : Set G.Point) := G.logSubgroup_connected h.mem_subgroup

end ideal

theorem ideal_iff_normal (W : Submodule ℚ (VecQ d)) :
    G.ideal W ↔ ∃ K : Subgroup G.Point, K.Normal ∧
      ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W :=
  ⟨fun h => ⟨_,h.normal,h.mem_subgroup⟩,fun ⟨K,hn,hK⟩ => G.ideal_of_normal K hn hK⟩

#print axioms ideal_iff_normal
#print axioms ideal_of_conj
#print axioms ideal.connected
end Cyclic.Orders.Nil.Model
