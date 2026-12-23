import OrdersDescentCentral
import OrdersNetworkFibre

/-! Central actions supplied by lattice-respecting real lifts. In particular
the top action keeps precisely the coordinates of maximal weight. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar Ext)
open scoped Classical
set_option autoImplicit false
variable {d t : ℕ} {G : Model d}

namespace Central
structure Lift (G : Model d) (t : ℕ) where
  toFun : Vec t → Vec d
  cont : Continuous toFun
  add : ∀ x y, toFun (x+y) = G.mul (toFun x) (toFun y)
  commute : ∀ x y, G.mul (toFun x) y = G.mul y (toFun x)
  lattice : ∀ x, integral x → integral (toFun x)

namespace Lift
variable (B : Lift G t)

lemma shifted (x : Vec t) (y : G.Space) :
    G.leftAction (B.toFun (Ext.rep (Ext.torus x))) y = G.leftAction (B.toFun x) y := by
  let n := x - Ext.rep (Ext.torus x)
  have hi : integral n := by
    intro i
    refine ⟨Ext.floorTuple x i,?_⟩
    simp only [n, Pi.sub_apply, Ext.rep_torus, sub_sub_cancel]
  have hx : B.toFun x = G.mul (B.toFun (Ext.rep (Ext.torus x))) (B.toFun n) :=
    (congrArg B.toFun (show x = Ext.rep (Ext.torus x) + n from (add_sub_cancel _ _).symm)).trans
      (B.add _ _)
  have hy : G.leftAction (B.toFun n) y = y := by
    obtain ⟨p, rfl⟩ := G.project_surjective y
    rw [G.leftAction_project, B.commute]
    exact G.project_eq.mpr (G.equiv_mul (B.lattice _ hi) _).symm
  conv_rhs => rw [hx, G.action_mul,hy]

lemma continuous : Continuous (fun p : Torus t × G.Space =>
    G.leftAction (B.toFun (Ext.rep p.1)) p.2) := by
  have ho : IsOpenMap (id : G.Space → G.Space) := fun _ h => by simpa using h
  have hq := ((Sharp.Vertical.torus_open t).prodMap ho).isQuotientMap
    ((Sharp.Vertical.torus_cont t).prodMap continuous_id)
    ((Sharp.Vertical.torus_onto t).prodMap Function.surjective_id)
  apply hq.continuous_iff.mpr
  change Continuous (fun p : Vec t × G.Space =>
    G.leftAction (B.toFun (Ext.rep (Ext.torus p.1))) p.2)
  simp only [B.shifted]
  exact G.continuous_action.comp ((B.cont.comp continuous_fst).prodMk continuous_snd)

end Lift

def ofLift (B : Lift G t) : Central G t where
  act z y := G.leftAction (B.toFun (Ext.rep z)) y
  cont := B.continuous
  zero := by
    intro y
    have hz : B.toFun 0 = 0 := by
      have h := B.add 0 0
      rw [add_zero] at h
      have he := congrArg (G.mul (G.inv (B.toFun 0))) h
      rw [← G.assoc, G.inv_mul, G.zero_mul] at he
      exact he.symm
    rw [Ext.rep_zero,hz,G.action_zero]
  add := by
    intro z u y
    have h := B.shifted (Ext.rep z + Ext.rep u) y
    rw [Ext.torus_add,Ext.torus_rep,Ext.torus_rep,B.add,G.action_mul] at h
    exact h
  commute := by
    intro z x y
    rw [← G.action_mul, B.commute, G.action_mul]
  preserving := fun _ => G.haar_invariant _

theorem ofLift_torus (B : Lift G t) (x : Vec t) (y : G.Space) :
    (ofLift B).act (Ext.torus x) y = G.leftAction (B.toFun x) y := B.shifted x y

theorem ofLift_mode (B : Lift G t) (F : G.Readout) (χ : Z t) (x : Vec t) (y : G.Space) :
    (ofLift B).mode F χ (G.leftAction (B.toFun x) y) =
      mFourier χ (Ext.torus x) * (ofLift B).mode F χ y := by
  rw [← ofLift_torus, mode_act]

end Central

namespace Model
variable (G : Model d)

def topPart (x : Vec d) : Vec d := fun i => if G.w i < G.step then 0 else x i

lemma level_topPart (x : Vec d) : G.level G.step (G.topPart x) :=
  fun _ hi => if_pos hi

lemma topPart_fixed {x : Vec d} (hx : G.level G.step x) : G.topPart x = x := by
  funext i
  by_cases h : G.w i < G.step
  · exact (if_pos h).trans (hx _ h).symm
  exact if_neg h

lemma topPart_mul (x y : Vec d) : G.mul (G.topPart x) y = G.topPart x + y :=
  funext fun i => G.mul_low (G.level_topPart x) (G.level_one _) i
    (Nat.lt_succ_of_le (G.degree i))

def topLift : Central.Lift G d where
  toFun := G.topPart
  cont := by
    apply continuous_pi
    intro i
    unfold topPart
    split
    · exact continuous_const
    · exact continuous_apply i
  add := by
    intro x y
    rw [G.topPart_mul]
    funext i
    by_cases h : G.w i < G.step <;> simp [topPart,h]
  commute := by
    intro x y
    rw [G.topPart_mul, add_comm]
    exact (funext fun i => G.mul_low (G.level_one y) (G.level_topPart x) i
      (by have := G.degree i; omega)).symm
  lattice := by
    intro x hx i
    unfold topPart
    split
    · exact ⟨0,by simp⟩
    · exact hx i

def topAction : Central G d := Central.ofLift G.topLift

theorem top_action_level {x : Vec d} (hx : G.level G.step x) (y : G.Space) :
    G.topAction.act (Ext.torus x) y = G.leftAction x y := by
  rw [topAction, Central.ofLift_torus]
  exact congrArg (fun v => G.leftAction v y) (G.topPart_fixed hx)

theorem top_mode_level (F : G.Readout) (χ : Z d) {x : Vec d} (hx : G.level G.step x) (y : G.Space) :
    G.topAction.mode F χ (G.leftAction x y) =
      mFourier χ (Ext.torus x) * G.topAction.mode F χ y := by
  rw [← G.top_action_level hx, Central.mode_act]

#print axioms Central.ofLift
#print axioms top_mode_level
end Model
end Cyclic.Orders.Nil
end
