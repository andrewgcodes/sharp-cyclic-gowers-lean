import DenomExactRows

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false

/-- Sharp mixed compression. Only the new generators contribute to r.
The fixed denominator in the new part is absorbed into their columns. -/
def Mixed : Prop := ∀ a : ℕ, ∃ c : ℕ,
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {n L b k : ℕ} {K : ℝ}, 2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L →
    b ≤ n → k ≤ n → ∀ (A : H → Prop) (f g j : H → V)
    (E : H × H → Prop) (P : Fin k → V), len (values f) ≤ 2^n → 1/K^a ≤ pr E →
    (∀ x y, E (x,y) → A x ∧ RBox b P (f x + g y + j (0-x-y))) →
    ∃ (S : H → Prop) (r : ℕ) (Z : Fin r → V),
      (∀ x, S x → A x) ∧ size H/K^c ≤ num S ∧ r ≤ c*L ∧
      ∀ x, S x → ∃ v w, f x = v + w ∧ RBox (n^c) P v ∧ IBox (n^c) Z w

/-- Common length and small joint additive defect for the coefficients. -/
def Individual : Prop := ∀ a : ℕ, ∃ c : ℕ,
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {n L : ℕ} {K : ℝ}, 2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L →
    ∀ f : H → V, len (defects f) ≤ K^a → len (values f) ≤ 2^n →
    ∃ (U : Fin (c*L) → V) (z : H → Fin (c*L) → ℤ) (t : H → V),
      (∀ x i, (z x i).natAbs ≤ 2^(n^c)) ∧ len (values t) ≤ K^c ∧
      len (defects z) ≤ K^c ∧ ∀ x, f x = ev U (z x) + t x

def RowCoverRank {H V : Type} [Fintype H] [AddCommGroup V]
    (B : H → H → V) (K : ℝ) (n L b : ℕ) : Prop :=
  ∃ d ≤ b*L^2, ∃ (W : Fin d → V) (S : H → Prop) (C : H → Finset V),
    size H/K^b ≤ num S ∧ (∀ h, len (C h) ≤ K^b) ∧
    ∀ h, S h → ∀ x, ∃ v ∈ C h, RBox (n^b) W (B h x - v)

def RowsRank : Prop := ∀ a : ℕ, ∃ b : ℕ,
  ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (n L : ℕ) (K : ℝ) (S : Finset V) (B : H → H → V)
    (P : Finset (H → V)) (D : Finset V),
    2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L → len S ≤ 2^n →
    len P ≤ K^a → len D ≤ K^a → normalized P → errors P ⊆ D →
    (∀ p ∈ P, spoken S a p) → (∀ h, spoken S a (B h)) → D ⊆ vocab S a →
    (∀ h, B h 0 = 0) → (∀ h, len (defects (B h)) ≤ K^a) →
    (∀ h k, ∃ p ∈ P, len (values (B h + B k - B (h+k) - p)) ≤ K^a) →
    RowCoverRank B K n L b

end Cyclic.Partners.Rank
end
