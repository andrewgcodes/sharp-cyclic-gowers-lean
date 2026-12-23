import OrdersShortLieJacobi

/-! Commutator constraints in rational ideals imply bracket
constraints by taking the derivative of the adjoint displacement.
This includes all layers of the filtration. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Filter Topology Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d i j : ℕ} {G : Model d} {W : Submodule ℚ (VecQ d)}

theorem bracket_mem_of_comm_log (G : Model d) (hW : G.ideal W) (x y : Vec d)
    (h : ∀ t : ℝ, G.log (G.comm (G.exp (t • x)) (G.exp y)) ∈ realSpace W) :
    extendC G.bracketQ x y ∈ realSpace W := by
  apply (realSpace W).closed_of_finiteDimensional.mem_of_tendsto
    (G.adj_deriv x y).tendsto_slope_zero
  filter_upwards with t
  simp only [zero_add,zero_smul,G.exp_zero,G.adj_at_zero]
  apply Submodule.smul_mem
  have he := (G.adjDiff_comm hW (G.exp (t • x)) (G.exp y)).mpr (h t)
  rw [G.log_exp] at he
  exact he

theorem bracket_level (G : Model d) {x y : Vec d} (hx : G.level i x) (hy : G.level j y) :
    G.level (i+j) (extendC G.bracketQ x y) := by
  rw [← G.mem_layerQ]
  apply G.bracket_mem_of_comm_log (G.layerQ_ideal _) x y
  intro t
  rw [G.log_mem_layerQ]
  refine G.level_comm ((G.exp_level _ _).mpr ?_) ((G.exp_level _ _).mpr hy)
  intro a ha
  rw [Pi.smul_apply,hx a ha,smul_zero]

theorem bracketQ_layer (G : Model d) {x y : VecQ d} (hx : x ∈ G.layerQ i) (hy : y ∈ G.layerQ j) :
    G.bracketQ x y ∈ G.layerQ (i+j) := by
  rw [← realQ_mem_realSpace_iff,← extendC_apply,G.mem_layerQ]
  exact G.bracket_level ((G.mem_layerQ i _).mp (realSpace_mem hx))
    ((G.mem_layerQ j _).mp (realSpace_mem hy))

namespace ideal
variable (h : G.ideal W)
include h

theorem bracket_left {x : Vec d} (hx : x ∈ realSpace W) (y : Vec d) :
    extendC G.bracketQ x y ∈ realSpace W := by
  apply G.bracket_mem_of_comm_log h x y
  intro t
  apply h.comm_log
  rw [G.log_exp]
  exact Submodule.smul_mem _ _ hx

theorem bracket_right (x : Vec d) {y : Vec d} (hy : y ∈ realSpace W) :
    extendC G.bracketQ x y ∈ realSpace W := by
  rw [G.bracket_skew,Submodule.neg_mem_iff]
  exact h.bracket_left hy x

theorem bracketQ_left {x : VecQ d} (hx : x ∈ W) (y : VecQ d) : G.bracketQ x y ∈ W := by
  rw [← realQ_mem_realSpace_iff,← extendC_apply]
  exact h.bracket_left (realSpace_mem hx) (realQ y)

theorem bracketQ_right (x : VecQ d) {y : VecQ d} (hy : y ∈ W) : G.bracketQ x y ∈ W := by
  rw [G.bracketQ_skew,Submodule.neg_mem_iff]
  exact h.bracketQ_left hy x

end ideal

theorem CommInto.bracket {U T : Submodule ℚ (VecQ d)} (h : G.CommInto U T W)
    (hW : G.ideal W) {x y : Vec d} (hx : x ∈ realSpace U) (hy : y ∈ realSpace T) :
    extendC G.bracketQ x y ∈ realSpace W := by
  apply G.bracket_mem_of_comm_log hW x y
  intro t
  exact h _ _ (by rw [G.log_exp]; exact Submodule.smul_mem _ _ hx) (by rwa [G.log_exp])

theorem CommInto.bracketQ {U T : Submodule ℚ (VecQ d)} (h : G.CommInto U T W)
    (hW : G.ideal W) {x y : VecQ d} (hx : x ∈ U) (hy : y ∈ T) : G.bracketQ x y ∈ W := by
  rw [← realQ_mem_realSpace_iff,← extendC_apply]
  exact h.bracket hW (realSpace_mem hx) (realSpace_mem hy)

#print axioms adj_deriv
#print axioms bracketQ_jacobi
#print axioms bracketQ_layer
#print axioms ideal.bracketQ_left
#print axioms ideal.bracketQ_right
#print axioms CommInto.bracketQ
end Cyclic.Orders.Nil.Model
end
