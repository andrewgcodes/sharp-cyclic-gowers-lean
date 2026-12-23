import OrdersCoefficientsNearFourRoundDefs

/-! Geometric extraction in a discretized family of legal frequencies.
The frequency label set is finite. The ambient error group need not be. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Grid (n d : ℕ) := Fin d → Fin (2^n)

def synth {n d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (a : Grid n d) : E :=
  ∑ i, ((a i).val:ℝ) • b i

def GridControl : Prop :=
  ∀ {n d J : ℕ}, 2 ≤ n → ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin d) ℝ E) (σ : ℝ), 0 < σ →
    ∀ (θ : Grid n d → E), (∀ a, ‖θ a - σ • synth b a‖ ≤ σ / (8*((d:ℝ)+1))) →
    ∀ (S : Grid n d → Prop), eps J ≤ Cube.pr S →
      ∃ W : Submodule ℝ E, finrank ℝ W * n ≤ J ∧
        ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ a, S a → |inner ℝ (θ a) x| ≤ R) →
          ∃ w ∈ W, ‖x-w‖ ≤ 8*((d:ℝ)+1)*R/σ

def AffineBasis : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {I J V : Type} [Fintype I] [Nonempty I] [Fintype J]
      [AddCommGroup V] [Module ℝ V] (u : I → ZMod p), Function.Injective u →
    ∀ (f : I → V) (φ : I × I → J), Fintype.card J ≤ 2^(A*n)*Fintype.card I →
      Fintype.card (ZMod p) ≤ 2^(A*n)*Fintype.card I →
      (∀ a b c d, φ (a,b) = φ (c,d) → u a-u b = u c-u d ∧ f a-f b = f c-f d) →
    ∃ (S : I → Prop) (i₀ : I) (r : ℕ) (v : Fin r → I) (coeffs : I → Vec r),
      eps (C*n) ≤ Cube.pr S ∧ S i₀ ∧ (∀ i, S (v i)) ∧ r ≤ C*n ∧
      (∀ a, S a → ∀ i, |coeffs a i| ≤ 1) ∧
      (∀ a, S a → f a - f i₀ = ∑ i, coeffs a i • (f (v i) - f i₀)) ∧
      ∀ a b c d, S a → S b → S c → S d → φ (a,b) = φ (c,d) →
        coeffs a - coeffs b = coeffs c - coeffs d

end Cyclic.Orders.NearFour.Metric
end
