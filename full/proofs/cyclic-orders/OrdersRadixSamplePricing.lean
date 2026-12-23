import OrdersRadixSuccessfulEvent

/-! A polynomial number of requests costs a linear number
of bits in the sampling length. The accuracy needed for each
decoder observation has the same scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}
variable {width : Fin r → ℕ} {q : (i : Fin r) → Low p → Fin (width i) → ℝ}
  {ε : ℝ}
open NearFour.Sweep (Seed)
variable {j : ℕ} {X : Type}
variable {J U₀ : ℕ}


lemma request_count (width : Fin r → ℕ) :
    Fintype.card (Requests width) = ∑ i, width i := by
  simp only [Requests,Fintype.card_sigma,Fintype.card_fin]

theorem request_budget (hn : 1 ≤ n) (hw : ∑ i, width i ≤ U₀*n^2) :
    Fintype.card (Requests width) ≤ 2^((U₀+2)*n) := by
  rw [request_count]
  exact_mod_cast (ArrayLift.DyadicBound.natural hn hw).2

def lengthRate (a r J : ℕ) := J + 2*density a r + 41

theorem length_bound (a r : ℕ) (hn : 1 ≤ n) (hj : j ≤ J*n) :
    sampleLength a r n j ≤ 2^(lengthRate a r J*n) := by
  unfold sampleLength length
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold cost tolerance lengthRate
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

lemma tolerance_bound (a r : ℕ) (hn : 1 ≤ n) :
    eps ((density a r+14)*n) ≤ eps (tolerance (density a r*n) (n+10)) := by
  apply Sharp.Select.eps_mono
  rw [tolerance,add_mul]
  omega

#print axioms request_count
#print axioms request_budget
#print axioms length_bound
#print axioms tolerance_bound

end Cyclic.Orders.Joint.Radix
end
