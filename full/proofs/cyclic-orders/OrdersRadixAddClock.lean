import OrdersRadixPairWrap

/-! Keep the actual representative on the left of a product.
Changing this factor solely by coset equivalence would not justify
right multiplication. Collect the two integral exponent lists first. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}
open ArrayLift (Sample Depth Filtered realWord filtered_word reduce_clocks)
open Rebase (digit digit_cast digit_real)
variable {k : ℕ} {S : ι → Low p → ZMod P → ℂ}
open NearFour.Exact (center center_bound)
variable {X : Type} {d : ℕ}
variable [NeZero P] [NeZero p]


theorem low_left (J : JointReadout k A L n S) (b c : Low p) {t : Vec 2}
    (h : Nil.integral (t-Rebase.low b)) :
    J.model.EquivMod (lowChart J (Rebase.low (b+c)))
      (J.model.mul (lowChart J t) (lowChart J (Rebase.low c))) := by
  obtain ⟨i,hi,hi'⟩ := lift_clock (x:=t 0) (b:=b 0) (h 0)
  obtain ⟨j,hj,hj'⟩ := lift_clock (x:=t 1) (b:=b 1) (h 1)
  have he := reduce_clocks J.clocks 0 (b+c) (l:=0)
    (i:=i+digit (c 0)) (j:=j+digit (c 1)) (by simp)
    (by rw [Int.cast_add,hi',digit_cast]; rfl)
    (by rw [Int.cast_add,hj',digit_cast]; rfl)
  have hh := ArrayLift.realWord_add J.clocks 0 i j 0 (digit (c 0)) (digit (c 1))
  simp only [Int.cast_zero,zero_add] at hh
  simp only [Int.cast_zero,Int.cast_add,hh] at he
  refine (low_representative J (b+c)).symm.trans ?_
  unfold lowChart
  rw [hi,hj]
  simpa only [Rebase.low,digit_real] using he

lemma low_chart_zero (J : JointReadout k A L n S) : lowChart J 0 = 0 := by
  simp only [lowChart,realWord,Pi.zero_apply,mul_zero,ArrayLift.power_zero,Model.zero_mul]

#print axioms low_left
#print axioms low_chart_zero

end Cyclic.Orders.Joint.Radix
end
