import OrdersMenuWords
import OrdersFibreExactFourCenter

/-! Congruence is used on the common horizontal displacement.
An additive constant in each lifted coordinate is allowed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts)
open NearFour.Exact (center center_circle)
variable {I J : Type} [Fintype J] {p n r : ℕ} [NeZero p]

def circle : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

lemma integer_iff {x : I → ℝ} : Integral x ↔ ∀ i, circle (x i) = 0 := by
  apply forall_congr'
  intro i
  change (∃ a : ℤ, x i = a) ↔ (x i : UnitAddCircle) = 0
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one]
  exact exists_congr fun _ => eq_comm

def Reads (a : I → ZMod p) (x : I → ℝ) (t : ZMod p) : Prop :=
  ∀ i, circle (x i) = ZMod.toAddCircle (a i*t)

lemma Reads.sub {a : I → ZMod p} {x y : I → ℝ} {s t : ZMod p} (hx : Reads a x s)
    (hy : Reads a y t) : Reads a (x-y) (s-t) := by
  intro i
  rw [Pi.sub_apply,map_sub,hx,hy,mul_sub,map_sub]

lemma Reads.scale {a : I → ZMod p} {x : I → ℝ} {s : ZMod p} (hx : Reads a x s)
    (j : ℕ) : Reads a (j • x) ((j:ZMod p)*s) := by
  intro i
  rw [Pi.smul_apply,map_nsmul,hx,show a i*((j:ZMod p)*s) = j • (a i*s) by
    rw [nsmul_eq_mul];ring,map_nsmul]

lemma Reads.zero {a : I → ZMod p} {x : I → ℝ} (hx : Reads a x 0) : Integral x :=
  integer_iff.mpr fun i => by rw [hx,mul_zero,map_zero]

def RegularLift (Z : ZMod p → I → ℝ) (a : I → ZMod p) :=
  ∃ b : I → UnitAddCircle, ∀ x i, circle (Z x i) = b i + ZMod.toAddCircle (a i*x)

lemma aug_lift {Z : ZMod p → Vec r} (hz : Lifts n Z) (t : ZMod p) :
    ∃ a, RegularLift (fun x => aug (Z (x+t))) a := by
  choose a ha using hz.character
  let f : Option (Fin r) → ZMod p := fun o => o.elim 0 a
  refine ⟨f,fun i => ZMod.toAddCircle (f i*t),?_⟩
  intro x i
  cases i with
  | none =>
    change ((1:ℝ) : UnitAddCircle) = ZMod.toAddCircle (0*t) + ZMod.toAddCircle (0*x)
    simp
  | some i =>
    obtain ⟨z,he⟩ := ha i (x+t)
    change circle (Z (x+t) i) = ZMod.toAddCircle (a i*t) + ZMod.toAddCircle (a i*x)
    have hi : circle (z:ℝ) = 0 := by
      change ((z:ℝ) : UnitAddCircle) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨z,by simp⟩
    rw [he,map_add,hi,add_zero,←map_add,←mul_add,add_comm t x,ZMod.toAddCircle_apply]
    rfl

lemma RegularLift.word {Z : ZMod p → I → ℝ} {a : I → ZMod p} (hz : RegularLift Z a)
    (w : J → ℤ) (h : ∑ j, w j = 0) (x : J → ZMod p) :
    Reads a (eval (Z ∘ x) w) (eval x w) := by
  obtain ⟨b,hb⟩ := hz
  intro i
  simp only [eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,map_sum,map_zsmul,
    hb,smul_add,sum_add_distrib,← sum_smul,h,zero_smul,zero_add,mul_sum,mul_smul_comm]

#print axioms RegularLift.word
end Cyclic.Orders.Joint.Menu
end
