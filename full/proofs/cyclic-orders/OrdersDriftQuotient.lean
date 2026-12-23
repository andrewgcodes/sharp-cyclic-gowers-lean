import OrdersNearFourGap
import OrdersNearFourRep
import OrdersCoefficientsNearFourDefs
import OrdersUnitsNearFourReadForms

/-! The real coordinate is never quotiented. The residue
coordinate is quotiented by the integers and the short period
space. This realizes the connected error relation on a group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}

def relations (U : Vec r) (W : Submodule ℝ (Vec r)) : AddSubgroup (Y r) where
  carrier := {y | Rep U W 0 y}
  zero_mem' := ⟨map_zero _,0,W.zero_mem,by simp⟩
  add_mem' := fun {x y} (hx : Rep U W 0 x) (hy : Rep U W 0 y) => by
    simpa only [Set.mem_ofPred_eq,zero_add] using hx.add hy
  neg_mem' := fun {x} (hx : Rep U W 0 x) => by simpa only [Set.mem_ofPred_eq,neg_zero] using hx.neg

abbrev Space (U : Vec r) (W : Submodule ℝ (Vec r)) := Y r ⧸ relations U W

def project (U : Vec r) (W : Submodule ℝ (Vec r)) : Y r →+ Space U W :=
  QuotientAddGroup.mk' _

def real (U : Vec r) (W : Submodule ℝ (Vec r)) : ℝ →+ Space U W :=
  (project U W).comp (AddMonoidHom.inl _ _)

def graph (U : Vec r) : Vec r →+ Y r :=
  (read U).toAddMonoidHom.prod (AddMonoidHom.id _)

def step (U : Vec r) (W : Submodule ℝ (Vec r)) : Vec r →+ Space U W :=
  (project U W).comp (graph U)

lemma project_zero (y : Y r) : project U W y = 0 ↔ Rep U W 0 y := by
  rw [project,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  rfl

lemma real_injective (U : Vec r) (W : Submodule ℝ (Vec r)) :
    Function.Injective (real U W) := by
  intro x y he
  have h : project U W (x-y,0) = 0 := (map_sub (real U W) x y).trans (sub_eq_zero.mpr he)
  have hh : read U 0 = x-y := ((project_zero _).mp h).1
  rw [map_zero] at hh
  exact sub_eq_zero.mp hh.symm

lemma graph_rep (z : Vec r) : Rep U W z (graph U z) :=
  ⟨rfl,0,W.zero_mem,by change Coord.integral (z+0-z);simp⟩

theorem equality (z : Vec r) (y : Y r) :
    step U W z = project U W y ↔ Rep U W z y := by
  change project U W (graph U z) = project U W y ↔ _
  rw [← sub_eq_zero,← map_sub,project_zero]
  constructor
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using (graph_rep (U:=U) (W:=W) z).sub h
  intro h
  simpa only [sub_self] using (graph_rep (U:=U) (W:=W) z).sub h

lemma close_iff (y : Y r) :
    Close (step U W) D (project U W y) ↔ NearFour.Slope.Small U W D y := by
  unfold Close NearFour.Slope.Small
  simp only [equality,Rep]

theorem step_zero (hg : Gap U W R) {z : Vec r} (hz : z ∈ W) : step U W z = 0 := by
  rw [← map_zero (project U W),equality]
  have h : Rep U W 0 0 := ⟨map_zero _,0,W.zero_mem,by simp⟩
  exact h.change hg (by simpa only [zero_sub] using W.neg_mem hz)

theorem near_zero (hg : Gap U W R) {z : Vec r} (hz : ‖z‖ ≤ R)
    (he : step U W z = 0) : z ∈ W :=
  Rep.mem hg ((equality z 0).mp (he.trans (map_zero _).symm)) hz

#print axioms real_injective
#print axioms equality
#print axioms near_zero
end Cyclic.Orders.Joint.Drift
end
