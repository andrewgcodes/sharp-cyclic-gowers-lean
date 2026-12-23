import OrdersFlagDefs
import OrdersDenomFlagDefs
import GowersPrime

/-! The translates in the symmetry estimate share one auxiliary
sample space, independent of both input functions and test vectors. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

open NearFour (Vec)

def diagProduct [Fact (Nat.Prime p)] (g : X p r → ℂ) (a : X p r)
    (b : Fin (copiesDiag r) → ZMod p) (x : ZMod p) :=
  ∏ j, twist r (g (fun i => a i + (commonSlope r * x + b j)))

def PhaseJensen (p r m : ℕ) [Fact (Nat.Prime p)] : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
    (a : Ω → X p r) (b : Ω → Fin (copiesDiag r) → ZMod p),
    ∀ f : ZMod p → ℂ, Bdd f → ∀ (V : X p r → Vec m →ₗ[ℝ] ℝ) (u : Vec m),
      ‖𝔼 h, avg f h * e (-V h u)‖ ^ (2^r * copiesDiag r) ≤
        𝔼 ω, (𝔼 h, avg f h * e (-(phase V (a ω) (b ω) (commonSlope r) h u))).re

def Restart (p r : ℕ) [Fact (Nat.Prime p)] : Prop :=
  ∀ {f : ZMod p → ℂ}, Bdd f → ∀ g : X p r → ℂ,
    ∃ (a : X p r) (b : Fin (copiesDiag r) → ZMod p),
      ‖𝔼 h, avg f h * g h‖ ^ copiesDiag r ≤ U r (fun x => f x * diagProduct g a b x)

#print PhaseJensen
#print Restart
end Cyclic.Orders.Flag
end
