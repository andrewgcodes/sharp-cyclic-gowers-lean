import OrdersRectNearFourIntegral

/-! Extend a lift tuple by the identity character. The two possible
carries cost at most one bit of joint defect entropy. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical
set_option autoImplicit false
variable {p d n : ℕ}

namespace Three
def ticks (x : ZMod p) : ℝ := (x.val:ℝ) / p

def clocked (Z : ZMod p → Vec d) (x : ZMod p) : Vec (d+1) :=
  Fin.cons (ticks x) (Z x)

lemma tick_cases [NeZero p] (x : ZMod p × ZMod p) : defect ticks x ∈ ({0,1} : Finset ℝ) := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [mem_insert,mem_singleton,defect]
  unfold ticks
  rcases lt_or_ge (x.1.val + x.2.val) p with h|h
  · left
    rw [ZMod.val_add_of_lt h,Nat.cast_add,add_div,sub_self]
  · right
    rw [ZMod.val_add_of_le h,Nat.cast_sub h,Nat.cast_add]
    field_simp
    ring

lemma clocked_regular [NeZero p] {Z : ZMod p → Vec d} (hZ : Regular n Z) :
    Regular (n+1) (clocked Z) := by
  let : DecidableEq (Vec (d+1)) := fun a b => Classical.propDecidable (a = b)
  let g := fun z : ℝ × Vec d => (Fin.cons z.1 z.2 : Vec (d+1))
  have h : Cube.values (defect (clocked Z)) ⊆
      (({0,1} : Finset ℝ) ×ˢ Cube.values (defect Z)).image g := by
    apply image_subset_iff.mpr
    intro x _
    refine mem_image.mpr ⟨(defect ticks x,defect Z x),mem_product.mpr
      ⟨tick_cases x,Cube.value_mem _ x⟩,?_⟩
    funext i
    cases i using Fin.cases <;> simp [g,defect,clocked]
  apply (card_le_card h).trans
  apply card_image_le.trans
  rw [card_product,pow_succ']
  exact Nat.mul_le_mul (by simp) hZ

lemma tick_zero [Fact (Nat.Prime p)] (w : Formal (ZMod p)) (h : w.eval ticks = 0) :
    w.eval id = 0 := by
  have hh := eval_lift w 1 (fun _ => 0) (f := ticks) (by simp [ticks])
  have he : w.eval (fun _ => (0:ℤ)) = 0 := by simp [Formal.eval]
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [he,Int.cast_zero,add_zero,h,eq_comm,div_eq_zero_iff] at hh
  have h0 : w.eval (fun x => ((1*x).val:ℤ)) = 0 := by exact_mod_cast hh.resolve_right hp
  have hc := eval_cast w 1
  rwa [h0,Int.cast_zero,one_mul,eq_comm] at hc

end Three
open Three

theorem with_clock [Fact (Nat.Prime p)] {Z : ZMod p → Vec d} (hn : 1 ≤ n)
    (hZ : Lifts n Z) : ∃ Y : ZMod p → Vec (d+1), Lifts (2*n) Y ∧
    ∀ w : Formal (ZMod p), w.eval Y = 0 → w.eval Z = 0 ∧ w.eval id = 0 := by
  have hle : n+1 ≤ 2*n := by omega
  refine ⟨clocked Z,⟨(Nat.succ_le_succ hZ.size).trans hle,?_,?_,?_⟩,?_⟩
  · intro x i
    cases i using Fin.cases with
    | zero =>
      have hx : (x.val:ℝ) ≤ p := by exact_mod_cast (ZMod.val_lt x).le
      have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
      rw [clocked,Fin.cons_zero,ticks,abs_of_nonneg (by positivity)]
      exact (div_le_one_of_le₀ hx hp.le).trans (one_le_pow₀ (by norm_num))
    | succ i =>
      rw [clocked,Fin.cons_succ]
      exact (hZ.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨1,fun x => ⟨0,by simp [clocked,ticks]⟩⟩
    | succ i => simpa [clocked] using hZ.character i
  · intro hp
    exact (clocked_regular hZ.regular).trans (Nat.pow_le_pow_right (by decide) hle)
  · intro w hw
    constructor
    · funext i
      rw [Formal.eval_apply]
      simpa only [Formal.eval_apply,clocked,Fin.cons_succ,Pi.zero_apply] using
        congrFun hw i.succ
    · apply tick_zero
      simpa only [Formal.eval_apply,clocked,Fin.cons_zero,Pi.zero_apply] using congrFun hw 0

#print axioms with_clock
end Cyclic.Orders.NearFour
end
