import OrdersGowersExactFourGoal
import OrdersDenomExactFourDefs

/-! Differencing the two step slots, and the local test obtained by
rounding the fractional readout. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m : ℕ}

def diff (V : Index p → Form m) (s x y : Index p) :=
  V s - V (s+x) - V (s+y) + V (s+x+y)

def diag [Fact (Nat.Prime p)] (V : Index p → Form m) (s h : Index p) :=
  diff V s (-h.1,-h.1) (-(h.2/2),-(h.2/2))

def proper (V : Index p → Form m) (s h : Index p) :=
  diff V s (h.1,0) (0,h.2)

def Doubling : Prop :=
  ∀ {p m : ℕ} [Fact (Nat.Prime p)], 2 < p → ∀ (γ : Fin m → ZMod p) (w f : ZMod p → ℝ),
    (∀ y, 0 < w y) → (𝔼 y, w y) = 1 → Glue.unit f → ∀ V : Index p → Form m,
    (∃ s : Index p, (mean γ w f V)^4 ≤ mean γ w f (diag V s)) ∧
    (∃ s : Index p, (mean γ w f V)^4 ≤ mean γ w f (proper V s))

def Leading (Z : ZMod p → Vec m) (T : Tri m) (V : Index p → Form m) : Prop :=
  ∃ F G : ZMod p → Vec m → ℝ, ∀ h l,
    V h l = T l (Z h.1) (Z h.2) + F h.1 l + G h.2 l

def Initial : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ (D : Index p → Prop) (ξ : Index p → ZMod p)
      {r s d e : ℕ} (X : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
      (W : Fin e → ℝ) (P : BiAffine r s) (Q : Fin d → BiAffine r s),
      Lifts (A*t^8) X → Lifts (A*t^8) Y → d ≤ A*t^8 → e ≤ A*t^10 →
      Refined (A*t^8) D (fun a b => ((ξ (a,b)).val:ℝ)/p) X Y U W P Q →
      ∃ m : ℕ, ∃ (γ : Fin m → ZMod p) (χ : Fin e → ZMod p)
        (Z : ZMod p → Vec m) (T : Tri m) (V : Index p → Form m),
        Lifts (C*t^8) Z ∧ StableGrid (C*t^8) Z ∧ (∀ x, Congruent γ x (Z x)) ∧
        (∃ i, γ i = 1) ∧ Leading Z T V ∧
        ∀ h, D h → Tracks γ χ (2^(C*t^8)) (V h) (ξ h)

end Cyclic.Orders.NearFour.Exact.Test
end
