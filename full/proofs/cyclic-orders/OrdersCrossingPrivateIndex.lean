import OrdersCrossingChosen

/-! For a signed comparison with a privately chosen entry,
produce a test whose variation is controlled by samples of
the same public entries. The choice may be discontinuous. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {I : Type} [Fintype I]


theorem eliminate_choice (hf : Bdd f)
    (P : I → X p (r+2) → ℂ) (hb : ∀ i, Bdd (P i)) (a : X p (r+1) → I)
    (hj : Fintype.card I ≤ 2^J) (hp : requiredSize (r+1) m J ≤ p)
    (hs : eps m ≤ (𝔼 v, avg f v * conj (P (a (Fin.tail v)) v)).re) :
    ∃ s : History p, s.length = r+1 ∧ ∃ g : X p (r+2) → ℂ, Bdd g ∧
      eps (finalCost (r+1) m) ≤ (𝔼 v, avg f v * conj (g v)).re ∧
      ReadsTable (fun v i => P i v) s m J g := by
  let _ : Nonempty I := ⟨a 0⟩
  have he : eps m ≤ (𝔼 v, avg f v * conj ((chosenList P hb a).test v)).re := by
    rw [chosen_value]
    exact hs
  have ht := (chosenList P hb a).eliminate hf hj hp he
  rw [chosen_entry] at ht
  exact ht

#print axioms eliminate_choice

end Cyclic.Orders.Joint.Crossing
end
