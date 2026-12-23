import OrdersRadixRestoreSites

/-! The table and the accuracy fix the frequency data
before taking a dense restriction. The translation and the
measured orbit can then depend on that restriction. -/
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


theorem arbitrary_pairs (a : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p : ℕ) [NeZero p] (m : ℕ)
      (D : Low p → Prop) (q : Low p → Fin m → ℝ),
      (∀ i, Freiman (G:=fun _ : Fin 2 => ZMod p) D (fun z => q z i)) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P : ℕ) [NeZero P], N ≤ P →
        ∃ (β : Low p → ZMod P) (u : Fin m → ZMod P), Calibrates q ε β u ∧
        ∀ E : Low p → Prop, (∀ z, E z → D z) → eps (a*n) ≤ pr E →
        ∃ t R W A, Measured K n (portion E t) (fun z => β (z+t)) R W A ∧
          eps (K*n+1) ≤ pr (restore t R) ∧ ∀ z, restore t R z → E z := by
  obtain ⟨K,hK,H⟩ := measure_pair (a+3)
  refine ⟨K,hK,?_⟩
  intro n hn p _ m D q hq ε hε
  obtain ⟨B,_,hc⟩ := calibrate q hε
  refine ⟨B^(m+1),?_⟩
  intro P _ hp
  obtain ⟨β,hβ⟩ := hc P hp
  refine ⟨β,_,hβ,?_⟩
  intro E he hm
  obtain ⟨t,ht⟩ := retain_narrow hm
  have hf := hβ.lines (G:=fun _ : Fin 2 => ZMod p) (coordinate_lines hq) he
  have hh : eps ((a+3)*n) ≤ pr (portion E t) :=
    (Sharp.Select.eps_mono (by rw [add_mul]; omega : a*n+6 ≤ (a+3)*n)).trans ht
  obtain ⟨R,W,A,h⟩ := H n hn p P (portion E t) (fun z => β (z+t))
    (fun _ hz => hz.2) (shifted_lines hf t) hh
  exact ⟨t,R,W,A,h,h.2.2.1.trans_eq (restore_mass t R).symm,restore_subset h⟩

#print axioms arbitrary_pairs

end Cyclic.Orders.Joint.Radix
end
