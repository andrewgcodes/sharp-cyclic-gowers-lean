import OrdersCoordAdjoint

/-! Commuting with a single rational direction costs at most the
dimension of the second layer. The constraint is defined over ℚ. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

lemma adjDiff_axis_rat (u : VecQ d) (i : Fin d) :
    rationalPoint (G.adjDiff (G.exp (realQ u)) (axis i 1)) :=
  G.adjDiff_rat (G.exp_rat (x := realQ u) (fun j => ⟨u j,rfl⟩))
    (rationalPoint_of_integral (by simpa using axis_int i 1))

def adjDiffQ (u : VecQ d) : VecQ d →ₗ[ℚ] VecQ d :=
  Fintype.linearCombination ℚ (fun i j => (G.adjDiff_axis_rat u i j).choose)

lemma adjDiffQ_axis (u : VecQ d) (i : Fin d) :
    realQ (G.adjDiffQ u (Pi.single i 1)) = G.adjDiff (G.exp (realQ u)) (axis i 1) := by
  funext j
  simp [adjDiffQ,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,ite_apply,
    Cyclic.Sharp.Vertical.realQ,← (G.adjDiff_axis_rat u i j).choose_spec]

lemma extend_adjDiffQ (u : VecQ d) : extendQ (G.adjDiffQ u) = G.adjDiff (G.exp (realQ u)) := by
  apply LinearMap.ext
  intro x
  rw [← unit_expansion x]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← realQ_unit,extendQ_apply,adjDiffQ_axis,realQ_unit]

theorem adjDiffQ_range (u : VecQ d) : (G.adjDiffQ u).range ≤ G.layerQ 2 := by
  rintro _ ⟨v,rfl⟩
  rw [← realQ_mem_realSpace_iff,G.mem_layerQ,← extendQ_apply,extend_adjDiffQ]
  exact G.adjDiff_second _ _

lemma adjDiffQ_cost (u : VecQ d) :
    finrank ℚ (VecQ d ⧸ (G.adjDiffQ u).ker) ≤ finrank ℚ (G.layerQ 2) := by
  rw [(G.adjDiffQ u).quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_mono (G.adjDiffQ_range u)

lemma adjDiffQ_zero (u : VecQ d) {x : Vec d}
    (hx : G.log x ∈ realSpace (G.adjDiffQ u).ker) :
    G.log (G.comm x (G.exp (realQ u))) = 0 := by
  rw [realSpace_ker,G.extend_adjDiffQ,LinearMap.mem_ker] at hx
  have he := G.adjDiff_comm G.ideal_bot (G.exp (realQ u)) x
  rw [← G.comm_log_swap,realSpace_bot] at he
  exact he.mp hx

lemma adjDiffQ_centralizes (u : VecQ d) {x : Vec d} (hx : G.log x ∈ realSpace (G.adjDiffQ u).ker) :
    G.adjDiff x (realQ u) = 0 := by
  have he := G.adjDiff_comm G.ideal_bot x (G.exp (realQ u))
  rw [G.log_exp,realSpace_bot] at he
  exact he.mpr (G.adjDiffQ_zero u hx)

#print axioms extend_adjDiffQ
#print axioms adjDiffQ_cost
#print axioms adjDiffQ_centralizes
end Cyclic.Orders.Nil.Model
