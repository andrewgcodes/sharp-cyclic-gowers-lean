import OrdersRadixPrepareMany

/-! The common prime can exceed any prescribed observation
length. The actual shifts, signals and retained domain may
depend on that prime while the density exponent is fixed. -/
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
  {ε : ℝ} [NeZero p]


theorem sequence_prime (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hq : ∀ i, TrueLines D (axis i) (q i)) (hε : 0 < ε) (T : ℕ) :
    ∃ P : ℕ, T ≤ P ∧ ∃ (_hp : Fact (Nat.Prime P)),
      let _ : Fact (Nat.Prime P) := _hp
      ∃ (β : Fin r → Low p → ZMod P) (u : (i : Fin r) → Fin (width i) → ZMod P)
        (E : Point (ZMod p) → Prop), (∀ x, E x → D x) ∧ eps (density a r*n) ≤ pr E ∧
        ∀ i : Fin r, Calibrates (q i) ε (β i) (u i) ∧
          Acquired (fee (density a i.val)) n E (axis i) (β i) := by
  obtain ⟨N,hN⟩ := sequence_at_modulus hn hd hq hε
  obtain ⟨P,hp,hP⟩ := Nat.exists_infinite_primes (max T N)
  let _ : Fact (Nat.Prime P) := ⟨hP⟩
  exact ⟨P,(le_max_left _ _).trans hp,⟨hP⟩,hN P ((le_max_right _ _).trans hp)⟩

#print axioms sequence_prime

end Cyclic.Orders.Joint.Radix
end
