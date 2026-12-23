import OrdersRadixCalibrate

/-! Preserving vector sums preserves all true line
identities on a partial table. Subsequent restrictions may
be made after fixing the frequency and the list of shifts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}
open Return.Product (Freiman)
open Rebase (Low)
open Sharp (eps)
open Cube (pr)
variable {n K : ℕ}


variable {G : Fin s → Type} [∀ i, AddCommGroup (G i)] [NeZero P]
    {q : (∀ i, G i) → Fin m → ℝ} {β : (∀ i, G i) → ZMod P}
    {u : Fin m → ZMod P} {D E : (∀ i, G i) → Prop}

theorem Calibrates.lines (h : Calibrates q ε β u) (hq : Freiman D q)
    (he : ∀ x, E x → D x) : Freiman E β := by
  intro i a b c d ha hb hc hd hf hh
  exact h.1 a b c d (hq i a b c d (he _ ha) (he _ hb) (he _ hc) (he _ hd) hf hh)

theorem coordinate_lines (hq : ∀ j, Freiman D (fun x => q x j)) : Freiman D q := by
  intro i a b c d ha hb hc hd hf hh
  exact funext fun j => hq j i a b c d ha hb hc hd hf hh

#print axioms Calibrates.lines
#print axioms coordinate_lines

end Cyclic.Orders.Joint.Radix
end
