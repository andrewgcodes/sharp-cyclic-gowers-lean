import OrdersRadixCompareRows

/-! One family of measured orbits serves the entire real
table. Only the sum of the required depths enters the width
hypothesis. The sampling law may be chosen after restriction. -/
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
variable {H : Fin r → Table p n} {U₀ : ℕ} [NeZero p]


theorem read_rows (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (hw : (∑ i, ∑ t, ((H i).depth t + 1)) ≤ U₀*n^2) :
    let j := (U₀+2)*n
    sampleLength a r n j ≤ 2^(lengthRate a r (U₀+2)*n) ∧
    Fintype.card (Names a r n j) ≤ 2^(nameRate a r (U₀+2)*n) ∧
    ∃ P : ℕ, sampleLength a r n j ≤ P ∧ ∃ hP : Fact (Nat.Prime P),
      let _ : Fact (Nat.Prime P) := hP
      ∃ (E : Point (ZMod p) → Prop) (M : Measurements p P (fun i => (H i).width)),
        Ready M a n j axis (fun i => (H i).targets) D E ∧
        ∀ μ : Law (Point (ZMod p)), (∀ x, 0 < μ.mass x → E x) →
        ∃ (z : Seed P) (S : Point (ZMod p) → Prop), 99/100 ≤ μ.probability S ∧
          (∀ x, S x → E x) ∧
          ∀ x y, S x → S y → M.names a n j axis z x = M.names a n j axis z y →
            (∀ t, M.close a n j axis z x y t) → RowsClose H axis x y := by
  have hw' : (∑ i, (H i).width) ≤ U₀*n^2 := by simpa only [Table.width_eq] using hw
  obtain ⟨hl,hc,P,hp,hP,E,M,hM⟩ :=
    priced_experiment (width:=fun i => (H i).width) (q:=fun i => (H i).targets)
      (axis:=axis) hn hd (fun i => (hh i).targets) hw'
  let _ : Fact (Nat.Prime P) := hP
  exact ⟨hl,hc,P,hp,hP,E,M,hM,hM.observe_rows hh⟩

#print axioms read_rows

end Cyclic.Orders.Joint.Radix
end
