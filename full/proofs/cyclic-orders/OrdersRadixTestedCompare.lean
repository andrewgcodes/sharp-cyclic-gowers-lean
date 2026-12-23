import OrdersRadixBothShifts

/-! On the same event, a comparison between any two
sites uses just their labels and sampled decoder values.
The queried shifts need not be identical. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n j l q : ℕ} {z : Seed P} {C : I → ℕ} {D R : I → Low p → Prop}
    {β : I → Low p → ZMod P} {W : I → Low p → ZMod P → ℂ}
    {A : I → Low p → ℂ} {b : X → I → Low p} {u : X → I → ZMod P}


variable [NeZero P]

def labelAt (j l q : ℕ) (z : Seed P) (β : Low p → ZMod P) (b : Low p) :=
  labels (bits (j+1) l q) z (β b)

lemma labelAt_count (j l q : ℕ) :
    Fintype.card (Labels (bits (j+1) l q)) = 2^(2*j+6*l+6*q+50) := by
  rw [bits_count]
  congr 1
  omega

omit [Fintype X] [Fintype I] in
theorem Tested.compare [NeZero p] {x y : X} (hx : Tested j l q z W β A b u x)
    (hy : Tested j l q z W β A b u y) (i : I)
    (h : Measured (C i) n (D i) (β i) (R i) (W i) (A i))
    (he : labelAt j l q z (β i) (b x i) = labelAt j l q z (β i) (b y i))
    (hs : SamplesClose (length (j+1) (tolerance l q)) z (W i (b x i)) (W i (b y i))
      (u x i) (u y i) (eps (tolerance l q))) :
    ‖chi (β i (b x i)) (u x i) - chi (β i (b y i)) (u y i)‖ ≤ eps q :=
  coded_accuracy (h.1.disk _) he hs (hx i).1 (hx i).2 (hy i).2

#print axioms labelAt_count
#print axioms Tested.compare

end Cyclic.Orders.Joint.Radix
end
