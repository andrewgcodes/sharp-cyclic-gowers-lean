import OrdersShortCentralComm
import OrdersDescentTorusAction

/-! Integral directions in exponential coordinates. The basis spans
the specified rational space. Its integer span need not be saturated. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Cyclic.Sharp.Vertical
open Cyclic.Sharp (Z Torus Ext)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

structure Columns (G : Model d) (N : Submodule ℚ (VecQ d)) (r : ℕ) where
  φ : VecQ r →ₗ[ℚ] VecQ d
  inj : Function.Injective φ
  range_eq : φ.range = N
  lattice : ∀ x : Vec r, integral x → integral (G.exp (extendQ φ x))

structure Frame (G : Model d) (N : Submodule ℚ (VecQ d)) (r : ℕ) extends Columns G N r where
  central : G.Central N

namespace Columns
variable (A : Columns G N r)

theorem range_real : (extendQ A.φ).range = realSpace N := by
  rw [extendQ_range,A.range_eq]

theorem mem_real (x : Vec r) : extendQ A.φ x ∈ realSpace N := by
  rw [← A.range_real]
  exact LinearMap.mem_range_self _ _

theorem column (j : Fin r) : integral (G.exp (realQ (A.φ (Pi.single j 1)))) := by
  rw [← extendQ_apply,realQ_unit]
  exact A.lattice _ (integral_unit j)

def retract : VecQ d →ₗ[ℚ] VecQ r :=
  (A.φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr A.inj)).choose

theorem retract_apply (x : VecQ r) : A.retract (A.φ x) = x :=
  LinearMap.congr_fun
    (A.φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr A.inj)).choose_spec x

theorem retract_real (x : Vec r) : extendQ A.retract (extendQ A.φ x) = x :=
  extendQ_right A.retract_apply x

theorem real_inj : Function.Injective (extendQ A.φ) :=
  Function.LeftInverse.injective A.retract_real

include A in
theorem dim_eq : r = finrank ℚ N := by
  rw [← A.range_eq,LinearMap.finrank_range_of_inj A.inj,finrank_fin_fun]

end Columns

namespace Frame
variable (A : Frame G N r)

def lift : Central.Lift G r where
  toFun x := G.exp (extendQ A.φ x)
  cont := G.smooth_exp.continuous.comp (extendQ A.φ).continuous_of_finiteDimensional
  add x y := by rw [map_add,A.central.add _ (A.mem_real y)]
  commute x y := (A.central y _ (A.mem_real x)).symm
  lattice := A.lattice

def action := Central.ofLift A.lift
abbrev mode (f : G.Readout) (χ : Z r) := A.action.mode f χ

def β (χ : Z r) : VecQ d →ₗ[ℚ] ℚ :=
  (Fintype.linearCombination ℚ (fun i => (χ i:ℚ))).comp A.retract

def ker (χ : Z r) := N ⊓ (A.β χ).ker

theorem β_apply (χ : Z r) (x : VecQ r) : A.β χ (A.φ x) = ∑ i, (χ i:ℚ)*x i := by
  rw [β,LinearMap.comp_apply,A.retract_apply,Fintype.linearCombination_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem act_torus (x : Vec r) (y : G.Space) :
    A.action.act (Ext.torus x) y = G.leftAction (G.exp (extendQ A.φ x)) y :=
  Central.ofLift_torus A.lift x y

theorem lift_mem (x : Vec r) : G.log (A.lift.toFun x) ∈ realSpace N := by
  change G.log (G.exp (extendQ A.φ x)) ∈ _
  rw [G.log_exp]
  exact A.mem_real x

theorem exists_lift (x : Vec d) (hx : G.log x ∈ realSpace N) : ∃ y, A.lift.toFun y = x := by
  rw [← A.range_real] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,(congrArg G.exp hy).trans (G.exp_log x)⟩

theorem act_left (z : Torus r) :
    ∃ x : Vec d, G.log x ∈ realSpace N ∧ A.action.act z = G.leftAction x :=
  ⟨_,A.lift_mem (Ext.rep z),rfl⟩

theorem left_act (x : Vec d) (hx : G.log x ∈ realSpace N) :
    ∃ z : Torus r, A.action.act z = G.leftAction x := by
  obtain ⟨y,rfl⟩ := A.exists_lift x hx
  exact ⟨Ext.torus y,funext (A.act_torus y)⟩

#print axioms lift
#print axioms β_apply
#print axioms left_act
end Frame
end Cyclic.Orders.Nil
end
