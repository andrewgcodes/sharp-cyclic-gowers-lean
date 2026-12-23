import OrdersCoefficientsTags

/-! Short split tables with separate bit and tag budgets. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V] {d : ℕ}

def Err (m r n : ℕ) (Q : V → Prop) (F : Tab m r H V) :=
  ∃ g, E m r n g ∧ ∀ p x z, Q (F p x z - g p x z)

variable [AddCommGroup H] [Module ℚ V]

def ShortX (L n : ℕ) (f : H → V) :=
  ∃ d ≤ L, ∃ (Y : H → Fin d → ℚ) (M : (Fin d → ℚ) →ₗ[ℚ] V),
    Regular n Y ∧ (∀ x, Short.SmallVec (2^L) (Y x)) ∧ ∀ x, f x = M (Y x)

def Base (r n L : ℕ) (Q : V → Prop) (F : H → Row r H V) :=
  ShortX L n F ∧ PrefixOK r n (fun _ => True) (fun v : H → V => ∀ x, Q (v x))
    (fun z x => F x z)

def Table (m r n L : ℕ) (Q : V → Prop) (F : Tab m r H V) :=
  PrefixOK m n (Base r n L Q) (fun f => Err 0 r n Q (fun _ => f)) F

def Code (m r n L : ℕ) (T : Tab m r H (Fin d → ℚ)) :=
  Ordered.B m r n T ∧ (∀ p, ShortX L n (T p)) ∧
    ∀ p x z, Short.SmallVec (2^L) (T p x z)

def Uses (L : ℕ) (A : Finset V) (x : V) :=
  ∃ d ≤ L, ∃ P : Fin d → V, (∀ i, P i ∈ A) ∧ RBox L P x

def Columns (L : ℕ) (A : Finset V) (M : (Fin d → ℚ) →ₗ[ℚ] V) :=
  ∀ i, Uses L A (M (Pi.single i 1))

end Cyclic.Orders.Coefficients
end
