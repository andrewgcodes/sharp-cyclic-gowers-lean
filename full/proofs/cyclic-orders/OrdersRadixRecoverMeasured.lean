import OrdersRadixDyadicTurns

/-! Compare real coordinates at two successful histories.
The same observed sites and phase labels are used along the
specified chain of requests. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n j l q : ℕ} {z : Seed P} {C : I → ℕ} {D R : I → Low p → Prop}
    {β : I → Low p → ZMod P} {W : I → Low p → ZMod P → ℂ}
    {A : I → Low p → ℂ} {b : X → I → Low p} {u : X → I → ZMod P}
variable {S r r' : ℝ} {x y : X} {m : ℕ}


variable [NeZero p] [NeZero P]

def query (β : I → Low p → ZMod P) (b : X → I → Low p) (u : X → I → ZMod P)
    (x : X) (i : I) := chi (β i (b x i)) (u x i)

def agree (n j l : ℕ) (z : Seed P) (β : I → Low p → ZMod P)
    (W : I → Low p → ZMod P → ℂ) (b : X → I → Low p) (u : X → I → ZMod P)
    (x y : X) (i : I) :=
  labelAt j l (n+10) z (β i) (b x i) = labelAt j l (n+10) z (β i) (b y i) ∧
  SamplesClose (length (j+1) (tolerance l (n+10))) z (W i (b x i)) (W i (b y i))
    (u x i) (u y i) (eps (tolerance l (n+10)))

theorem Tested.recover (hx : Tested j l (n+10) z W β A b u x)
    (hy : Tested j l (n+10) z W β A b u y)
    (h : ∀ i, Measured (C i) n (D i) (β i) (R i) (W i) (A i))
    (hS : 0 < S) (hm : S ≤ ((2:ℝ)^n)^m) (hr : |r| ≤ S/8) (hr' : |r'| ≤ S/8)
    (ι : ℕ → I)
    (hf : ∀ i ≤ m, ‖e (((2:ℝ)^n)^i*(r/S)) - query β b u x (ι i)‖ ≤ eps (n+10))
    (hg : ∀ i ≤ m, ‖e (((2:ℝ)^n)^i*(r'/S)) - query β b u y (ι i)‖ ≤ eps (n+10))
    (ha : ∀ i ≤ m, agree n j l z β W b u x y (ι i)) :
    |r-r'| < 1/(100*(2:ℝ)^n) := by
  apply dyadic_turns hS hm hr hr' (query β b u x ∘ ι) (query β b u y ∘ ι) hf hg
  intro i hi
  exact hx.compare hy (ι i) (h _) (ha i hi).1 (ha i hi).2

#print axioms Tested.recover

end Cyclic.Orders.Joint.Radix
end
