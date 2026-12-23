import OrdersRadixCalibrationLines

/-! The measurement cost precedes the choice of the
original real table. Only the high modulus threshold depends
on the table and desired precision. -/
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


theorem calibrated_pairs (a : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p : ℕ) [NeZero p] (m : ℕ)
      (D : Low p → Prop) (q : Low p → Fin m → ℝ), (∀ z, D z → Narrow z) →
      (∀ i, Freiman (G:=fun _ : Fin 2 => ZMod p) D (fun z => q z i)) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P : ℕ) [NeZero P], N ≤ P →
        ∃ (β : Low p → ZMod P) (u : Fin m → ZMod P), Calibrates q ε β u ∧
        ∀ E : Low p → Prop, (∀ z, E z → D z) → eps (a*n) ≤ pr E →
        ∃ R W A, Measured K n E β R W A := by
  obtain ⟨K,hK,H⟩ := measure_pair a
  refine ⟨K,hK,?_⟩
  intro n hn p _ m D q hd hq ε hε
  obtain ⟨B,_,hc⟩ := calibrate q hε
  refine ⟨B^(m+1),?_⟩
  intro P _ hp
  obtain ⟨β,hβ⟩ := hc P hp
  refine ⟨β,_,hβ,?_⟩
  intro E he hm
  exact H n hn p P E β (fun z hz => hd _ (he z hz))
    (hβ.lines (G:=fun _ : Fin 2 => ZMod p) (coordinate_lines hq) he) hm

#print axioms calibrated_pairs

end Cyclic.Orders.Joint.Radix
end
