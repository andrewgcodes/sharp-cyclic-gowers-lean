import OrdersCoefficientsInterfaces
import OrdersDropUnary

noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {d e m r : ℕ}

abbrev X (d : ℕ) := Fin d → ℚ
abbrev Mat (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] := X d →ₗ[ℚ] V

structure Controls (B : Balls V) (A : Finset V) (t n L : ℕ)
    (T : Tab m r H (X d)) (S : H → Prop) (M : H → Mat d V) where
  P : H × H × H → Prop
  pop : eps n ≤ Cube.pr P
  mem : ∀ a b c, P (a,b,c) → S a ∧ S b ∧ S c
  k : ℕ
  dim : k ≤ L
  W : H → Fin k → V
  sources : ∀ u i, Uses L A (W u i)
  ref : H → Mat d V
  C1 : H → Mat d (X d)
  C2 : H → Mat d (X d)
  C3 : H → Mat d (X d)
  cheap1 : ∀ a, E m r n (fun p x z => C1 a (T p x z))
  cheap2 : ∀ b, E m r n (fun p x z => C2 b (T p x z))
  cheap3 : ∀ c, E m r n (fun p x z => C3 c (T p x z))
  J1 : H × H × H → Mat d V
  J2 : H × H × H → Mat d V
  J3 : H × H × H → Mat d V
  ker1 : ∀ a b c, P (a,b,c) → (C1 a).ker ≤ (J1 (a,b,c)).ker
  ker2 : ∀ a b c, P (a,b,c) → (C2 b).ker ≤ (J2 (a,b,c)).ker
  ker3 : ∀ a b c, P (a,b,c) → (C3 c).ker ≤ (J3 (a,b,c)).ker
  rem : ∀ a b c, P (a,b,c) → ∀ i, Thick B t (RBox L (W (a+b+c)))
    ((M a + M b + M c - ref (a+b+c) - J1 (a,b,c) - J2 (a,b,c) - J3 (a,b,c)) (Pi.single i 1))
  cols : ∀ a, Columns L A (M a)
  colsRef : ∀ u, Columns L A (ref u)
  cols1 : ∀ w, Columns L A (J1 w)
  cols2 : ∀ w, Columns L A (J2 w)
  cols3 : ∀ w, Columns L A (J3 w)

def Eq6 (B : Balls V) (A : Finset V) (t n L : ℕ)
    (F : H → Tab m r H V) (P : Fin e → V) (T : Tab m r H (X d))
    (S : H → Prop) (M : H → Mat d V) : Prop :=
  Eq5 B A t n L F P T S M ∧ Nonempty (Controls B A t n L T S M)

end Cyclic.Orders.Drop.Metric
end
