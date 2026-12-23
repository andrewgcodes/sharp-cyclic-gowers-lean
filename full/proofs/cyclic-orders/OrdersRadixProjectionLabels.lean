import OrdersRadixTestMeasurements

/-! Label each projection once at the precision chosen
for the full list. The restored frequency is evaluated at
the original physical pair, even after translation. -/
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


variable [Fact (Nat.Prime P)] {M : Measurements p P width} {z : Seed P}

abbrev Names (a r n j : ℕ) := Fin r → Labels (bits (j+1) (density a r*n) (n+10))

def Measurements.names (M : Measurements p P width) (a n j : ℕ)
    (axis : Fin r → Fin 3) (z : Seed P) (x : Point (ZMod p)) : Names a r n j :=
  fun i => labelAt j (density a r*n) (n+10) z (M.freq i) (pairAt (axis i) x)

theorem names_count (a r n j : ℕ) : Fintype.card (Names a r n j) =
    2^((2*j+6*(density a r*n)+6*(n+10)+50)*r) := by
  simp only [Names,Fintype.card_fun,Fintype.card_fin,labelAt_count,pow_mul]

theorem Measurements.Valid.phase [NeZero p] (h : M.Valid a n axis q E)
    (x : Point (ZMod p)) (t : Requests width) :
    ‖e (q t.1 (pairAt (axis t.1) x) t.2) -
      query M.frequency (M.input axis) M.shifts x t‖ ≤ eps (n+10) := by
  rw [query,Measurements.frequency,Measurements.input,sub_add_cancel]
  exact (h t.1).1.2 _ _

omit [Fact (Nat.Prime P)] in
lemma names_eq {x y : Point (ZMod p)}
    (h : M.names a n j axis z x = M.names a n j axis z y) (t : Requests width) :
    labelAt j (density a r*n) (n+10) z (M.frequency t) (M.input axis x t) =
      labelAt j (density a r*n) (n+10) z (M.frequency t) (M.input axis y t) := by
  simp only [labelAt,Measurements.frequency,Measurements.input,sub_add_cancel]
  exact congrFun h t.1

#print axioms names_count
#print axioms Measurements.Valid.phase
#print axioms names_eq

end Cyclic.Orders.Joint.Radix
end
