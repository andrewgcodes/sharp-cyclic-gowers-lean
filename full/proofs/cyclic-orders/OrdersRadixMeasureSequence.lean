import OrdersRadixMeasureCosts

/-! Select successive dense restrictions with the current
completion threshold. This retains all earlier tests and
does not intersect separately chosen successful sets. -/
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


variable [NeZero p] [NeZero P]

theorem select_sequence (hd : eps (a*n) ≤ pr D)
    (h : ∀ i : Fin r, Prepared (density a i.val) (fee (density a i.val)) n D (axis i) (β i)) :
    ∃ E : Point (ZMod p) → Prop, (∀ x, E x → D x) ∧ eps (density a r*n) ≤ pr E ∧
      ∀ i : Fin r, Acquired (fee (density a i.val)) n E (axis i) (β i) := by
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ E : Point (ZMod p) → Prop, (∀ x, E x → D x) ∧ eps (density a k*n) ≤ pr E ∧
        ∀ i : Fin r, i.val < k → Acquired (fee (density a i.val)) n E (axis i) (β i) := by
    induction k with
    | zero => exact ⟨D,fun _ hx => hx,hd,fun _ hi => by omega⟩
    | succ k ih =>
      obtain ⟨E,he,hm,hh⟩ := ih (by omega)
      let i : Fin r := ⟨k,hk⟩
      obtain ⟨S,hs,hM,hS⟩ := h i E he hm
      refine ⟨S,fun x hx => he x (hs x hx),hM,?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        exact hS
      exact (hh j (by have : j.val ≠ k := fun heq => hji (Fin.ext heq); omega)).restrict hs
  obtain ⟨E,he,hm,hh⟩ := go r le_rfl
  exact ⟨E,he,hm,fun i => hh i i.isLt⟩

#print axioms select_sequence

end Cyclic.Orders.Joint.Radix
end
