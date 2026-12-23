import OrdersRadixProjectionLabels

/-! Combine the common calibrated data with the noisy turn
estimate. Equality of the projection labels and closeness of
the sampled values suffice for real coordinate recovery. -/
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
  {x y : Point (ZMod p)} {S u v' : ℝ}

def Measurements.close (M : Measurements p P width) (a n j : ℕ)
    (axis : Fin r → Fin 3) (z : Seed P) (x y : Point (ZMod p)) (t : Requests width) :=
  SamplesClose (sampleLength a r n j) z
    (M.signal t.1 (M.input axis x t)) (M.signal t.1 (M.input axis y t))
    (M.shifts x t) (M.shifts y t) (eps (tolerance (density a r*n) (n+10)))

def reads (n m : ℕ) (axis : Fin r → Fin 3)
    (q : (i : Fin r) → Low p → Fin (width i) → ℝ)
    (ι : ℕ → Requests width) (x : Point (ZMod p)) (S u : ℝ) :=
  ∀ i ≤ m, q (ι i).1 (pairAt (axis (ι i).1) x) (ι i).2 = ((2:ℝ)^n)^i*(u/S)

theorem Measurements.Valid.recover [NeZero p] (h : M.Valid a n axis q E)
    (hx : M.good a n j axis z x) (hy : M.good a n j axis z y)
    (he : M.names a n j axis z x = M.names a n j axis z y)
    (hS : 0 < S) (hm : S ≤ ((2:ℝ)^n)^m) (hu : |u| ≤ S/8) (hv : |v'| ≤ S/8)
    (ι : ℕ → Requests width) (hr : reads n m axis q ι x S u) (hr' : reads n m axis q ι y S v')
    (hc : ∀ i ≤ m, M.close a n j axis z x y (ι i)) : |u-v'| < 1/(100*(2:ℝ)^n) := by
  unfold Measurements.good at hx hy
  refine hx.recover (C:=fun t => fee (density a t.1.val))
    (D:=fun t => M.marked t.1) (R:=fun t => M.retained t.1)
    hy (fun t => (h t.1).2.1) hS hm hu hv ι ?_ ?_ ?_
  · intro i hi
    rw [← hr i hi]
    exact h.phase x (ι i)
  · intro i hi
    rw [← hr' i hi]
    exact h.phase y (ι i)
  exact fun i hi => ⟨names_eq he (ι i),hc i hi⟩

#print axioms Measurements.Valid.recover

end Cyclic.Orders.Joint.Radix
end
