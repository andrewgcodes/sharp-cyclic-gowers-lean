import OrdersRadixMeasurements

/-! A single seed works on a set of large probability
under any law supported on the final triples. The cost uses
the total number of requests across all projections. -/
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


def sampleLength (a r n j : ℕ) :=
  length (j+1) (tolerance (density a r*n) (n+10))

variable [Fact (Nat.Prime P)] {M : Measurements p P width}

def Measurements.good (M : Measurements p P width) (a n j : ℕ)
    (axis : Fin r → Fin 3) (z : Seed P) :=
  Tested j (density a r*n) (n+10) z (fun t => M.signal t.1)
    M.frequency (fun t => M.amplitude t.1) (M.input axis) M.shifts

theorem Measurements.Valid.test [NeZero p] (h : M.Valid a n axis q E)
    (hn : 1 ≤ n) (hj : Fintype.card (Requests width) ≤ 2^j)
    (hp : sampleLength a r n j ≤ P)
    (μ : Law (Point (ZMod p))) (hμ : ∀ x, 0 < μ.mass x → E x) :
    ∃ z : Seed P, 99/100 ≤ μ.probability (M.good a n j axis z) := by
  exact test_both (I:=Requests width) (C:=fun t => fee (density a t.1.val))
    (D:=fun t => M.marked t.1) (R:=fun t => M.retained t.1)
    (β:=M.frequency) (A:=fun t => M.amplitude t.1) (W:=fun t => M.signal t.1)
    (b:=M.input axis) (n:=n) (q:=n+10) (l:=density a r*n)
    μ (fun t => (h t.1).2.1) hj (fun t => amplitude_bits a t.1 hn) hp
    (fun x hx t => (h t.1).2.2 x (hμ x hx)) M.shifts

#print axioms Measurements.Valid.test

end Cyclic.Orders.Joint.Radix
end
