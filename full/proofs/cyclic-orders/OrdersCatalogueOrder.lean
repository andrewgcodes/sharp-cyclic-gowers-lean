import OrdersChartAny

/-! Explicit costs for the one-direction reduction. The polynomial
powers may be large but are fixed before choosing precision. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}

def width (n : ℕ) := 2^n-1
def count (n : ℕ) := (2^n)^16

lemma width_succ (n : ℕ) : width n+1 = 2^n :=
  Nat.sub_add_cancel (by exact Nat.one_le_pow n 2 (by decide))

lemma rate_width (n : ℕ) : rate (width n) = eps n := by
  rw [rate,eps,← Nat.cast_add_one,width_succ,Nat.cast_pow,Nat.cast_ofNat]

lemma index_size (B J : ℕ) :
    Counting.size (Index B J) = (J:ℝ)*(B+1)^2 := by
  simp only [Counting.size,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,sq]

lemma order_eq (B : ℕ) : order B = (B+1)^12305 := by
  unfold order Gradient.total Gradient.height Gradient.wide Gradient.three
  generalize B+1 = W
  ring

lemma count_width (n : ℕ) :
    Counting.size (Index (width n) (count n)) = ((2:ℝ)^n)^18 := by
  rw [index_size,← Nat.cast_add_one,width_succ,count]
  push_cast
  ring

lemma width_cost (n : ℕ) :
    10*((width n+1)^5*Chart.scalar (2^n)) ≤ 2^(27*n+4) := by
  rw [width_succ,Chart.scalar,Nat.pow_add,show 27*n=n*27 by omega,pow_mul]
  rw [show (2^n)^5*((2^n)^2)^11 = ((2:ℕ)^n)^27 by ring,mul_comm]
  exact Nat.mul_le_mul_left _ (by decide)

lemma large_count (n : ℕ) : NeZero (count n) := ⟨by unfold count;positivity⟩

#print axioms order_eq
#print axioms width_cost
end Cyclic.Orders.Joint.Catalogue
end
