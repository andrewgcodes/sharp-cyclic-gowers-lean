import OrdersRadixChainLaw

/-! On the retained event every row at each actual
projection is recovered with the same real tolerance.
The comparison permits different depths on different rows. -/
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


def RowsClose (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (x y : Point (ZMod p)) : Prop :=
  ∀ i (t : Fin (H i).rows),
    |(H i).val (pairAt (axis i) x) t - (H i).val (pairAt (axis i) y) t| <
      1/(100*(2:ℝ)^n)

variable [Fact (Nat.Prime P)] {M : Measurements p P (fun i => (H i).width)}

theorem Ready.observe_rows (h : Ready M a n j axis (fun i => (H i).targets) D E)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (μ : Law (Point (ZMod p))) (hμ : ∀ x, 0 < μ.mass x → E x) :
    ∃ (z : Seed P) (S : Point (ZMod p) → Prop), 99/100 ≤ μ.probability S ∧
      (∀ x, S x → E x) ∧
      ∀ x y, S x → S y → M.names a n j axis z x = M.names a n j axis z y →
        (∀ t, M.close a n j axis z x y t) → RowsClose H axis x y := by
  obtain ⟨z,S,hm,hs,hv⟩ := h.event μ hμ
  refine ⟨z,S,hm,hs,?_⟩
  intro x y hx hy he hc i t
  have hb := (hh i).2
  exact hv x y hx hy he _ _ _ _ ((H i).bound_pos t) le_rfl
    (hb _ (projected_point (h.1 x (hs x hx)) _) t)
    (hb _ (projected_point (h.1 y (hs y hy)) _) t)
    (requestAt H i t) (reads_table H axis i t x) (reads_table H axis i t y) (fun _ _ => hc _)

#print axioms Ready.observe_rows

end Cyclic.Orders.Joint.Radix
end
