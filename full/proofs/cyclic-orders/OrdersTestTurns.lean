import OrdersTestExtension
import OrdersOrderedNearFourPhase
import DenomScalarKernel

/-! A signal on the integer lattice is given by a real
linear readout modulo one. Zero-dimensional lattices are
included. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open NearFour.Torsion (turns exp_turns)
lemma char_sum {V : Type} [AddCommGroup V] (e : AddChar V ℂ) (f : Fin m → V) :
    e (∑ i, f i) = ∏ i, e (f i) := by
  suffices h : ∀ S : Finset (Fin m), e (∑ i ∈ S, f i) = ∏ i ∈ S, e (f i) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

namespace Signal
variable (χ : Signal m)

def character : AddChar (Z m) ℂ where
  toFun := χ
  map_zero_eq_one' := χ.at_zero
  map_add_eq_mul' := χ.on_add

def axis (i : Fin m) : Z m := Pi.single i 1

def turnForm : Z m →+ ℝ :=
  AddMonoidHom.mk' (fun z => ∑ i, z i • turns (χ (axis i))) (by
    intro x y
    simp only [Pi.add_apply,add_smul,sum_add_distrib])

lemma literal (x : Z m) :
    NearFour.Torsion.phase (χ.turnForm x) = χ x := by
  let e := NearFour.Torsion.phase
  have hx : ∑ i, x i • axis i = x := by
    funext i
    simp only [axis,Finset.sum_apply,Pi.smul_apply]
    simp [Pi.single_apply]
  change e (∑ i, x i • turns (χ (axis i))) = χ.character x
  conv_rhs => rw [← hx]
  rw [char_sum,char_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [AddChar.map_zsmul_eq_zpow,AddChar.map_zsmul_eq_zpow]
  exact congrArg (· ^ (x i)) (exp_turns _ (χ.unit _))

lemma phase_eq (x : ℝ) : NearFour.Torsion.phase x = Denom.Scalar.phase x := by
  change Gowers.e x = _
  unfold Gowers.e Denom.Scalar.phase
  push_cast
  congr 1
  ring

theorem rounded (x : Z m) (u : ℝ) :
    4 * |u - (-χ.turnForm) x - round (u - (-χ.turnForm) x)| ≤
      χ.err x (NearFour.Torsion.phase u) := by
  apply (Denom.Scalar.chord_lower _).trans_eq
  rw [← phase_eq,AddMonoidHom.neg_apply,sub_neg_eq_add,AddChar.map_add_eq_mul,χ.literal]
  rfl

#print axioms literal
#print axioms rounded
end Signal
end Cyclic.Orders.Joint.Test
end
