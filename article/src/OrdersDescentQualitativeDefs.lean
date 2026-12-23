import OrdersBalanceWeak

/-! A qualitative inverse statement on primes, testing arbitrary integer
polynomial curves on the block of representatives. For fixed threshold,
the model and continuous readout come from a single finite list. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Regular
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p : ℕ}

def Entry.block [NeZero p] (A : Entry s) (u : ℤ → Vec A.dim) (x : ZMod p) : ℂ :=
  A.readout (A.model.project (u x.val))

def Qualitative (s : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (η : ℝ) (S : Finset (Entry s)) (P : ℕ), 0 < η ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ A ∈ S, ∃ u : ℤ → Vec A.dim, A.model.Curve u ∧ η ≤ ‖correlation f (A.block u)‖

theorem Weak.qualitative (h : Weak s) : Qualitative s := by
  intro δ hd hu
  obtain ⟨η,S,P,he,H⟩ := h δ hd hu
  refine ⟨η,S,P,he,?_⟩
  intro p _ hp hP f hf hf'
  obtain ⟨A,hA,g,hg⟩ := H p hp hP f hf hf'
  exact ⟨A,hA,g.path,g.curve,hg⟩

#print axioms Weak.qualitative
end Cyclic.Orders.Nil.Balance
end
