import OrdersRadixMeasureSequence

/-! Each projection has its own list of real targets.
Take the maximum of the modulus thresholds before applying
any of the measurement restrictions. -/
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


theorem prepare_many (a : ℕ) (hn : 2 ≤ n)
    (hq : ∀ i, TrueLines D (axis i) (q i)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : ℕ) [NeZero P], N ≤ P →
      ∃ (β : Fin r → Low p → ZMod P) (u : (i : Fin r) → Fin (width i) → ZMod P),
        ∀ i : Fin r, Calibrates (q i) ε (β i) (u i) ∧
          Prepared (density a i.val) (fee (density a i.val)) n D (axis i) (β i) := by
  choose N hN using fun i : Fin r => (Classical.choose_spec (prepare (density a i.val))).2
    n hn p D (axis i) (width i) (q i) (hq i) ε hε
  refine ⟨univ.sup N,?_⟩
  intro P _ hp
  choose β u h using fun i : Fin r => hN i P ((le_sup (f:=N) (mem_univ i)).trans hp)
  exact ⟨β,u,h⟩

theorem sequence_at_modulus (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hq : ∀ i, TrueLines D (axis i) (q i)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : ℕ) [NeZero P], N ≤ P →
      ∃ (β : Fin r → Low p → ZMod P) (u : (i : Fin r) → Fin (width i) → ZMod P)
        (E : Point (ZMod p) → Prop), (∀ x, E x → D x) ∧ eps (density a r*n) ≤ pr E ∧
        ∀ i : Fin r, Calibrates (q i) ε (β i) (u i) ∧
          Acquired (fee (density a i.val)) n E (axis i) (β i) := by
  obtain ⟨N,hN⟩ := prepare_many a hn hq hε
  refine ⟨N,?_⟩
  intro P _ hp
  obtain ⟨β,u,h⟩ := hN P hp
  obtain ⟨E,he,hm,hM⟩ := select_sequence hd (fun i => (h i).2)
  exact ⟨β,u,E,he,hm,fun i => ⟨(h i).1,hM i⟩⟩

#print axioms prepare_many
#print axioms sequence_at_modulus

end Cyclic.Orders.Joint.Radix
end
