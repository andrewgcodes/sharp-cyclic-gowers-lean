import OrdersCoefficientsDefs

/-! The three comparison stages distinguish the alphabet, the metric
radius, the dyadic density exponent and the rank/bit budget. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r d e : ℕ}

structure Eq5 (B : Balls V) (A : Finset V) (t n L : ℕ)
    (F : H → Tab m r H V) (P : Fin e → V) (T : Tab m r H (Fin d → ℚ))
    (S : H → Prop) (M : H → (Fin d → ℚ) →ₗ[ℚ] V) : Prop where
  dim : d ≤ L
  width : e ≤ L
  sources : ∀ i, Uses L A (P i)
  code : Code m r n L T
  cols : ∀ a, Columns L A (M a)
  pop : eps n ≤ Cube.pr S
  fit : ∀ a, S a → Err m r n (Thick B t (RBox L P))
    (F a - fun p x z => M a (T p x z))
  palette : ∃ G : Ordered.Idx n → Tab m r H V, ∀ a b, ∃ i,
    Err m r n (Thick B t (RBox L P)) (F a + F b - F (a+b) - G i)

structure Eq9 (B : Balls V) (A : Finset V) (t n L : ℕ)
    (F : H → Tab m r H V) (P : Fin e → V) (T : Tab m r H (Fin d → ℚ))
    (S : H → Prop) (M : H → (Fin d → ℚ) →ₗ[ℚ] V) : Prop where
  dim : d ≤ L
  width : e ≤ L
  sources : ∀ i, Uses L A (P i)
  code : Code m r n L T
  cols : ∀ a, Columns L A (M a)
  fit : ∀ a, S a → Err m r n (Thick B t (RBox L P))
    (F a - fun p x z => M a (T p x z))
  mixed : ∃ (M' M'' : H → (Fin d → ℚ) →ₗ[ℚ] V) (s : H),
    eps n ≤ Cube.pr (fun y : (Fin m → H) × H × H => S y.2.1 ∧
      ∃ g : Row r H (H → V), D r n g ∧
        ∀ z x, Thick B t (RBox L P)
          ((M y.2.1 + M' y.2.2 + M'' (s-y.2.1-y.2.2)) (T y.1 x z) - g z x))

end Cyclic.Orders.Coefficients
end
