import OrdersCoefficientsNearFourRecord
import DenomScalarKernel
import Mathlib.Algebra.Category.Grp.Injective

/-! Character extension is purely algebraic. Differences of independent
extensions give a nonnegative kernel on the entire target, even outside
the subgroup carrying the metric errors. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {E G J : Type} [AddCommGroup E] [AddCommGroup G] [AddCommGroup J]

theorem extend_of_kernel [DivisibleBy J ℤ] (π : E →+ G) (L : E →+ J)
    (h : ∀ x, π x = 0 → L x = 0) : ∃ f : G →+ J, ∀ x, f (π x) = L x := by
  let P := π.toIntLinearMap
  let g := L.toIntLinearMap
  have hk : P.ker ≤ g.ker := fun x hx => h x hx
  let s := P.ker.liftQ g hk
  let b := P.quotKerEquivRange
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible J).extension_property
    P.range.subtype P.range.subtype_injective (s.comp b.symm.toLinearMap)
  refine ⟨f.toAddMonoidHom,fun x => ?_⟩
  have he := LinearMap.congr_fun hf (b (Submodule.Quotient.mk x))
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at he
  exact he

def turn (x : UnitAddCircle) : ℂ := x.toCircle
def quotient : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

@[simp] lemma norm_turn (x : UnitAddCircle) : ‖turn x‖ = 1 := Circle.norm_coe _
@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]
lemma turn_add (x y : UnitAddCircle) : turn (x+y) = turn x * turn y := by
  simp only [turn,AddCircle.toCircle_add,Circle.coe_mul]
lemma turn_neg (x : UnitAddCircle) : turn (-x) = conj (turn x) := by
  rw [turn,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  rfl
lemma turn_sub (x y : UnitAddCircle) : turn (x-y) = turn x * conj (turn y) := by
  rw [sub_eq_add_neg,turn_add,turn_neg]
lemma turn_real (x : ℝ) : turn (quotient x) = Denom.Scalar.phase x := by
  change ((AddCircle.toCircle (x:UnitAddCircle)):ℂ) = _
  rw [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Denom.Scalar.phase,mul_comm]

lemma quot_int (a : ℤ) : quotient a = 0 := by
  change ((a:ℝ):UnitAddCircle) = 0
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨a,by rw [zsmul_eq_mul,mul_one]⟩

lemma residue_unique {x y : ℝ} (h : quotient x = quotient y) (hxy : |x-y| < 1) :
    x = y := by
  rw [← sub_eq_zero,← map_sub] at h
  change ((x-y:ℝ):UnitAddCircle) = 0 at h
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at hj
  rw [← hj,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hxy
  have hj' : j.natAbs < 1 := by exact_mod_cast hxy
  have h0 : j = 0 := by omega
  rw [h0,Int.cast_zero] at hj
  exact sub_eq_zero.mp hj.symm

lemma unwrap {u : UnitAddCircle} (h : ‖turn u-1‖ ≤ 1/50) :
    ∃ x : ℝ, |x| ≤ 1/100 ∧ quotient x = u := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) u
  change ‖turn (quotient t) - 1‖ ≤ 1/50 at h
  rw [turn_real] at h
  refine ⟨t-(round t:ℝ),by linarith only [h,Denom.Scalar.chord_lower t],?_⟩
  rw [map_sub,quot_int,sub_zero]
  rfl

variable {p : ℕ} [NeZero p]
def joint (a : ZMod p) (χ : G →+ UnitAddCircle) : ZMod p × G →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x => ZMod.toAddCircle (a*x.1) + χ x.2) (by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,mul_add,map_add]
    abel)

lemma joint_eq (a : ZMod p) (χ : G →+ UnitAddCircle) (x : ZMod p × G) :
    turn (joint a χ x) = Gowers.chi a x.1 * turn (χ x.2) := by
  rw [joint,AddMonoidHom.mk'_apply,turn_add]
  rfl

#print axioms extend_of_kernel
#print axioms unwrap
end Cyclic.Orders.NearFour.Metric
end
