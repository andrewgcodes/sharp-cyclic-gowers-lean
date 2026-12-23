import OrdersRadixSamplePricing

/-! A separate phase label is needed only for each
projection, with precision determined by the longest common
progression. Bound the names and samples before the prime. -/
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


def nameRate (a r J : ℕ) := (2*J+6*density a r+116)*r

theorem names_bound (a r : ℕ) (hn : 1 ≤ n) (hj : j ≤ J*n) :
    Fintype.card (Names a r n j) ≤ 2^(nameRate a r J*n) := by
  rw [names_count,nameRate,Nat.mul_right_comm _ r n]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.mul_le_mul_right
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem priced_experiment [NeZero p] (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hq : ∀ i, TrueLines D (axis i) (q i)) (hw : ∑ i, width i ≤ U₀*n^2) :
    let j := (U₀+2)*n
    sampleLength a r n j ≤ 2^(lengthRate a r (U₀+2)*n) ∧
    Fintype.card (Names a r n j) ≤ 2^(nameRate a r (U₀+2)*n) ∧
    ∃ P : ℕ, sampleLength a r n j ≤ P ∧ ∃ hP : Fact (Nat.Prime P),
      let _ : Fact (Nat.Prime P) := hP
      ∃ (E : Point (ZMod p) → Prop) (M : Measurements p P width), Ready M a n j axis q D E := by
  have hn' : 1 ≤ n := by omega
  exact ⟨length_bound a r hn' le_rfl,names_bound a r hn' le_rfl,
    experiment hn hd hq (request_budget hn' hw)⟩

#print axioms names_bound
#print axioms priced_experiment

end Cyclic.Orders.Joint.Radix
end
