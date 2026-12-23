import OrdersGowersBalanceModes
import OrdersDenomBalanceMap
import SharpShortBalanceMean

/-! At step zero the model is a point. At step one the first-step
increment is constant, so avoiding a single character makes the cycle
average of its mode vanish exactly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open MeasureTheory Finset UnitAddTorus
open Sharp (Ext Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d} {χ : Z d} {F : G.Readout}


theorem distributed_zero (h : G.step = 0) : Distributed G := by
  have hz (x : Vec d) : x = 0 := G.level_end (h.symm ▸ G.level_one x)
  have hu (y : G.Space) : y = G.project 0 := by
    obtain ⟨x,rfl⟩ := G.project_surjective y
    exact congrArg _ (hz x)
  intro F ε hε
  refine ⟨∅,0,?_⟩
  intro p _ _ _ g _
  have he : ⇑F = fun _ => F (G.project 0) := funext fun y => congrArg F (hu y)
  rw [Cycle.mean,he]
  simp [hε.le]

def firstTest (h : G.step = 1) (hχ : χ ≠ 0) : Test G where
  k := 1
  pos := le_rfl
  le := h.ge
  l := χ
  ne := hχ
  support i hi := (hi (le_antisymm ((G.degree i).trans_eq h) (G.positive i))).elim
  kills i j he := by have := G.positive i; have := G.positive j; omega

lemma path_increment (h : G.step = 1) (g : Cycle G p) (n : ℤ) :
    g.path (n+1) = G.mul (g.path 1) (g.path n) := by
  funext i
  have hi := (G.degree i).trans_eq h
  rw [G.mul_low (G.level_one _) (G.level_one _) _ (by omega)]
  let v : Fin 2 → ℤ := ![1,n]
  have hc := (g.curve.cube 0 v).boolPoly i
  rw [show G.w i = 1 by have := G.positive i; omega] at hc
  have hd := (Model.poly_faces (0 : Fin (1+1)) hc).2.2
  have he := IntegerCurve.constant hd ({0} : Vertex 1) ∅
  norm_num [Model.upper,Model.lower,affine,v,g.zero,add_comm n 1] at he
  rw [add_comm n 1]
  exact sub_eq_iff_eq_add.mp he

lemma mode_cycle_zero (h : G.step = 1) (F : G.Readout) (hχ : χ ≠ 0) [NeZero p]
    (g : Cycle G p) (ht : ¬(firstTest h hχ).hit g.path) :
    g.mean (G.topAction.mode F χ) = 0 := by
  let A := G.topAction.mode F χ
  let c := mFourier χ (Ext.torus (g.path 1))
  have hc : c ≠ 1 := by
    unfold c
    rw [Sharp.Vertical.mFourier_torus]
    apply Sharp.Balance.Escape.phase_ne
    simpa only [Test.hit,Test.value,firstTest,lead,zero_add,g.zero,sub_zero] using ht
  have hz : G.level G.step (g.path 1) := by rw [h]; exact G.level_one _
  have step (x : ZMod p) : c * A (G.project (g.rep x)) = A (G.project (g.rep (x+1))) := by
    have he : G.project (g.path ((x.val:ℤ)+1)) = G.project (g.rep (x+1)) :=
      G.project_eq.mpr (g.periodic _ _ (by simp))
    rw [← he,path_increment h,← G.leftAction_project]
    exact (G.top_mode_level F χ hz (G.project (g.rep x))).symm
  have he : c * g.mean A = g.mean A := by
    rw [Cycle.mean,mul_expect]
    exact Fintype.expect_equiv (Equiv.addRight 1) _ _ step
  exact (mul_eq_zero.mp (show (c-1) * g.mean A = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hc)

lemma active_first (h : G.step = 1) (F : G.Readout) (hχ : Active G χ) :
    Accurate (G.topAction.mode F χ) := by
  have hl : χ ≠ 0 := by
    rintro rfl
    obtain ⟨z,_,hz⟩ := hχ
    exact hz (by simp [mFourier_zero])
  intro ε hε
  refine ⟨{firstTest h hl},0,?_⟩
  intro p _ _ _ g hg
  rw [active_mean F hχ,mode_cycle_zero h F hl g (hg _ (mem_singleton_self _)),sub_zero,norm_zero]
  exact hε.le

#print axioms distributed_zero
#print axioms path_increment
#print axioms active_first

end Cyclic.Orders.Nil.Balance
end
