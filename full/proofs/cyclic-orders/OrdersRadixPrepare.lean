import OrdersRadixPrepared

/-! A list of genuine real targets on the original shadow
fixes the high modulus threshold. At each larger modulus the
same frequency and shifts serve all dense restrictions. -/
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


def TrueLines (D : Point (ZMod p) → Prop) (i : Fin 3)
    (q : Low p → Fin m → ℝ) :=
  ∀ j, Freiman (G:=fun _ : Fin 2 => ZMod p) (projected D i) (fun z => q z j)

theorem prepare (a : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p : ℕ) [NeZero p]
      (D : Point (ZMod p) → Prop) (i : Fin 3) (m : ℕ) (q : Low p → Fin m → ℝ),
      TrueLines D i q → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P : ℕ) [NeZero P], N ≤ P →
        ∃ (β : Low p → ZMod P) (u : Fin m → ZMod P),
          Calibrates q ε β u ∧ Prepared a K n D i β := by
  obtain ⟨K,hK,H⟩ := arbitrary_pairs (a+1)
  refine ⟨K,hK,?_⟩
  intro n hn p _ D i m q hq ε hε
  obtain ⟨N,hN⟩ := H n hn p m (projected D i) q hq ε hε
  refine ⟨N,?_⟩
  intro P _ hp
  obtain ⟨β,u,hc,hm⟩ := hN P hp
  exact ⟨β,u,hc,prepare_from_pairs hn hm⟩

#print axioms prepare

end Cyclic.Orders.Joint.Radix
end
