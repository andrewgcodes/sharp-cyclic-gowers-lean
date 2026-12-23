import OrdersPromoteDefs
import OrdersCoordAdjoint

noncomputable section
namespace Cyclic.Orders.Nil.Model
open Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d j : ℕ} (G : Model d)

/-- Every intermediate rational subspace of two consecutive layers is an ideal. -/
theorem ideal_between_layers (hj : 2 ≤ j) {W : Submodule ℚ (VecQ d)}
    (hl : G.layerQ j ≤ W) (hu : W ≤ G.layerQ (j-1)) : G.ideal W := by
  have level {x} (hx : x ∈ realSpace W) := (G.mem_layerQ (j-1) x).mp (realSpace_mono hu hx)
  apply G.ideal_of_conj
  · intro x hx y hy
    have hd : G.logMul x y - (x+y) ∈ realSpace (G.layerQ j) := by
      rw [G.mem_layerQ]
      intro i hi
      exact G.cross_vanish (G.logMul_law i) (level hx) (level hy) (by omega)
    simpa only [sub_add_cancel] using
      (realSpace W).add_mem (realSpace_mono hl hd) ((realSpace W).add_mem hx hy)
  intro t x hx
  have hd := G.adjDiff_comm (G.layerQ_ideal j) (G.exp t) (G.exp x)
  rw [G.log_exp,G.log_mem_layerQ,G.adjDiff_apply] at hd
  have hc := (G.level_mono (show j ≤ 1 + (j-1) by omega)
    (G.level_comm (G.level_one (G.exp t)) ((G.exp_level _ _).mpr (level hx))))
  have he := (realSpace W).add_mem (realSpace_mono hl (hd.mpr hc)) hx
  simpa only [sub_add_cancel,logMul,G.exp_log,G.exp_neg] using he

theorem ideal_faceSpace (hj : 3 ≤ j) (B : ℕ) : G.ideal (G.faceSpace j B) :=
  G.ideal_between_layers (by omega : 2 ≤ j) (G.le_faceSpace _ _) (G.faceSpace_le _ _)

#print axioms ideal_faceSpace
end Cyclic.Orders.Nil.Model
end
