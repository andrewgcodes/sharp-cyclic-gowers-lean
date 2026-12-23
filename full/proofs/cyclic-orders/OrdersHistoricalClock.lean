import OrdersHistoricalHidden
import OrdersRectNearFourClock
import OrdersReturnNearFourMerge

/-! One clock suffices for an arbitrary signed list of endpoints,
including several visits to the same endpoint. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open NearFour.Three (ticks clocked clocked_regular)
open NearFour.PairProof (front back front_append back_append)
variable {J : Type} [Fintype J] {p r s n : ℕ}

lemma tick_zero [NeZero p] (x : J → ZMod p) (w : J → ℤ)
    (h : Menu.eval (ticks ∘ x) w = 0) : Menu.eval x w = 0 := by
  have ht (z : ZMod p) : Menu.circle (ticks z) = ZMod.toAddCircle z := by
    rw [ZMod.toAddCircle_apply]
    rfl
  apply ZMod.toAddCircle_eq_zero.mp
  rw [← Menu.eval_map]
  have H := congrArg Menu.circle h
  rw [← Menu.eval_map,map_zero] at H
  simp only [Function.comp_apply,ht] at H
  exact H

theorem add_clock [NeZero p] {Z : ZMod p → Vec r} (hz : Lifts n Z) :
    Lifts (n+1) (clocked Z) := by
  refine ⟨Nat.succ_le_succ hz.size,?_,?_,?_⟩
  · intro x i
    cases i using Fin.cases with
    | zero =>
      have hx : (x.val:ℝ) ≤ p := by exact_mod_cast (ZMod.val_lt x).le
      have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
      rw [clocked,Fin.cons_zero,ticks,abs_of_nonneg (by positivity)]
      exact (div_le_one_of_le₀ hx hp.le).trans (one_le_pow₀ (by norm_num))
    | succ i =>
      rw [clocked,Fin.cons_succ]
      exact (hz.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨1,fun x => ⟨0,by simp [clocked,ticks]⟩⟩
    | succ i => simpa [clocked] using hz.character i
  intro _
  exact clocked_regular hz.regular

theorem split_clock [NeZero p] (Z : ZMod p → Vec r) (x : J → ZMod p) (w : J → ℤ)
    (h : Menu.eval (clocked Z ∘ x) w = 0) :
    Menu.eval x w = 0 ∧ Menu.eval (Z ∘ x) w = 0 := by
  constructor
  · apply tick_zero
    simpa only [Menu.eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,
      clocked,Fin.cons_zero] using congrFun h 0
  funext i
  simpa only [Menu.eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,
    clocked,Fin.cons_succ] using congrFun h i.succ

theorem split_join (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (x : J → ZMod p) (w : J → ℤ)
    (h : Menu.eval ((fun a => Fin.append (Z a) (Y a)) ∘ x) w = 0) :
    Menu.eval (Z ∘ x) w = 0 ∧ Menu.eval (Y ∘ x) w = 0 := by
  constructor
  · simpa only [Menu.eval,map_sum,map_zsmul,Function.comp_apply,front_append,map_zero] using
      congrArg (front r s) h
  simpa only [Menu.eval,map_sum,map_zsmul,Function.comp_apply,back_append,map_zero] using
    congrArg (back r s) h

lemma aug_zero (Z : ZMod p → Vec r) (x : J → ZMod p) (w : J → ℤ)
    (hw : ∑ j, w j = 0) (hz : Menu.eval (Z ∘ x) w = 0) :
    Menu.eval (fun j => Menu.aug (Z (x j))) w = 0 := by
  funext i
  cases i with
  | none => simp [Menu.eval,Finset.sum_apply,Menu.aug,← Int.cast_sum,hw]
  | some i =>
    simpa only [Menu.eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,
      Menu.aug] using congrFun hz i

#print axioms split_clock
#print axioms split_join
end Cyclic.Orders.Joint.Response
end
