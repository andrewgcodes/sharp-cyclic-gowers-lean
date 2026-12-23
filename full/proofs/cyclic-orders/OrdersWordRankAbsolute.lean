import OrdersWordRankShort

/-! A polynomial multiplier is unnecessary in the
absolute conclusion over the reals. The one required counting
estimate allows both the previous generators and the new cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


variable [Fintype X] [Nonempty X]

def Growth (n k : ℕ) (A : ℝ → Prop) :=
  ∃ T : Finset ℝ, T.card ≤ 2^(n*k) ∧ ∀ x, Sum A (2^(2*n)) x → x ∈ T

theorem limited_of_growth (hn : 1 ≤ n) (hk : k+1 ≤ 2^n)
    {A : ℝ → Prop} (h : Growth n k A) : Limited n (k+1) A := by
  obtain ⟨T,hT,hA⟩ := h
  refine restrict A T ?_ hA ?_
  · apply hT.trans_lt
    apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
    rw [Nat.mul_succ]
    omega
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ hk

theorem absolute (f : X → ℝ) (A : ℝ → Prop) (hn : 1 ≤ n) (hk : k+1 ≤ 2^n)
    (h : Growth n k A) (E : X → Prop) (hp : eps t ≤ pr E) (D : ℕ) (hD : 1 ≤ D)
    (hf : ∀ x, E x → A (D • f x)) :
    ∃ d ≤ k, ∃ (P : Fin d → ℝ) (z : ℝ → Fin d → ℤ) (S : X → Prop),
      (∀ y j, (z y j).natAbs ≤ 2^n) ∧ (∀ x, S x → E x) ∧ eps (t+n) ≤ pr S ∧
      ∀ x, S x → f x = ev P (z (f x)) :=
  capture f A (limited_of_growth hn hk h) E hp D hD hf

#print axioms absolute
end Cyclic.Orders.Joint.Packing
end
