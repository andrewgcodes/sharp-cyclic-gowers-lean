import OrdersChartData

/-! Remove dummy long positions when evaluating the slope.
The test vectors can continue to range over the full box. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
variable [NeZero p] {Z : ZMod p → Vec r}
variable (A : Data n K C Z)
namespace Data

def trim : Coeff r →+ Coeff r where
  toFun u i := if ‖A.axis i‖ ≤ radius C then u i else 0
  map_zero' := by ext; simp
  map_add' x y := by
    ext i
    by_cases h : ‖A.axis i‖ ≤ radius C <;> simp [h]

lemma trim_entry (u : Coeff r) (i : Fin r) :
    A.trim u i = if ‖A.axis i‖ ≤ radius C then u i else 0 := rfl

theorem trim_fine (x : ZMod p) : A.trim (A.fine x) = A.fine x := by
  funext i
  rw [trim_entry]
  split
  · rfl
  rename_i hi
  apply Int.cast_injective (α:=ℝ)
  rw [fine,A.parts.readout,ShortGrid.mask_apply,if_neg hi,Int.cast_zero]

theorem dual_step (x : Coeff r) (i : Fin r) :
    A.dual (A.vec x) i = (A.trim x i:ℝ) := by
  have h (j) : A.dual (col C (A.axis j)) i =
      if i = j then (if ‖A.axis i‖ ≤ radius C then 1 else 0) else 0 := by
    unfold col
    by_cases hi : i=j
    · subst j
      split <;> simp [A.basis]
    split <;> simp [A.basis,hi]
  rw [vec,ShortGrid.combine_apply,map_sum,Finset.sum_apply,trim_entry]
  simp only [map_zsmul,Pi.smul_apply,h]
  by_cases hi : ‖A.axis i‖ ≤ radius C <;> simp [hi]

theorem secant {x y} {u : Coeff r} (h : Z x - Z y = A.vec u) :
    A.coarse x = A.coarse y ∧ A.fine x - A.fine y = A.trim u := by
  have hd (i) := congrArg (fun z => A.dual z i) h
  have hu (i) : A.dual (Z x) i - A.dual (Z y) i = (A.trim u i:ℝ) := by
    simpa only [map_sub,Pi.sub_apply,A.dual_step] using hd i
  constructor
  · funext i
    apply Int.cast_injective (α:=ℝ)
    have hi := hu i
    by_cases hh : ‖A.axis i‖ ≤ radius C
    · simp only [coarse,A.parts.long,LinearMap.sub_apply,Pi.sub_apply,ShortGrid.mask_apply,
        if_pos hh,sub_self]
    simpa only [coarse,A.parts.long,LinearMap.sub_apply,Pi.sub_apply,ShortGrid.mask_apply,
      if_neg hh,trim_entry,sub_zero,Int.cast_zero,sub_eq_zero] using hi
  funext i
  apply Int.cast_injective (α:=ℝ)
  have hi := hu i
  by_cases hh : ‖A.axis i‖ ≤ radius C
  · simpa only [Pi.sub_apply,Int.cast_sub,fine,A.parts.readout,ShortGrid.mask_apply,if_pos hh,
      trim_entry] using hi
  simp [fine,A.parts.readout,ShortGrid.mask_apply,trim_entry,hh]

#print axioms secant
end Data
end Cyclic.Orders.Joint.Chart
end
