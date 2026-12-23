import OrdersRadixPairGrade

/-! A bounded centered clock and any other lift of its value
give the same coset. The integer correction can be negative and need
not satisfy a size bound. -/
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


variable [NeZero p]

lemma lift_clock {x : ℝ} {b : ZMod p} (h : ∃ q : ℤ, x - center b = q) :
    ∃ l : ℤ, (p:ℝ)*x = l ∧ (l : ZMod p) = b := by
  obtain ⟨q,hq⟩ := h
  refine ⟨digit b + (p:ℤ)*q,?_,?_⟩
  · rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,digit_real,← mul_add]
    exact congrArg ((p:ℝ)*·) (by rw [← hq]; ring)
  simp [digit_cast]

variable [NeZero P]

theorem low_lift (J : JointReadout k A L n S) (b : Low p) {t : Vec 2}
    (h : Nil.integral (t-Rebase.low b)) :
    J.model.EquivMod (lowVisit J b) (lowChart J t) := by
  obtain ⟨i,hi,hi'⟩ := lift_clock (x:=t 0) (b:=b 0) (h 0)
  obtain ⟨j,hj,hj'⟩ := lift_clock (x:=t 1) (b:=b 1) (h 1)
  have he := reduce_clocks J.clocks 0 b (l:=0) (i:=i) (j:=j) (by simp) hi' hj'
  rw [lowChart,hi,hj]
  simpa only [Int.cast_zero,lowVisit] using he

theorem low_wrap (J : JointReadout k A L n S) (b : Low p) {t : Vec 2}
    (h : Nil.integral (t-Rebase.low b)) :
    J.model.EquivMod (lowChart J (Rebase.low b)) (lowChart J t) :=
  (low_representative J b).symm.trans (low_lift J b h)

theorem low_lift_read (J : JointReadout k A L n S) (i : ι) (b : Low p) {t : Vec 2}
    (h : Nil.integral (t-Rebase.low b)) : J.read i (lowChart J t) = S i b 0 :=
  ((J.decoder i).invariant.eq (low_wrap J b h)).symm.trans (low_read J i b)

#print axioms lift_clock
#print axioms low_lift
#print axioms low_wrap
#print axioms low_lift_read

end Cyclic.Orders.Joint.Radix
end
