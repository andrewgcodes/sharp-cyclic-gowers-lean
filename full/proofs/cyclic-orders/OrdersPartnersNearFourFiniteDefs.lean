import OrdersPartnersNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Sharp (eps)
def FiniteShared : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → N ≤ n →
    ∀ {G I J X Y : Type} [Fintype G] [AddCommGroup G] [Fintype I] [Fintype J],
    Real.log (Fintype.card G) ≤ (n:ℝ)^3 →
    ∀ S : Finset (Fourier.Char G), S.Nonempty → (S+S).card ≤ 2^n*S.card →
    ∀ (p : Law I) (q : Law J) (E : I × J → Prop), eps n ≤ (p.prod q).probability E →
    ∀ (u : I → Fourier.Char G → X) (v : J → Fourier.Char G → Y),
      (∀ i, (S.image (u i)).card ≤ 2^n) → (∀ j, (S.image (v j)).card ≤ 2^n) →
    ∃ T ⊆ S, S.card ≤ 2^(C*n)*T.card ∧ ∃ E' : I × J → Prop, (∀ z, E' z → E z) ∧
      eps (C*n) ≤ (p.prod q).probability E' ∧ ∀ z, E' z → ∀ x ∈ T, ∀ y ∈ T,
        x-y ∈ (2^(C*n)) • (partDiff S (u z.1) ∪ partDiff S (v z.2))

end Cyclic.Orders.NearFour
end
