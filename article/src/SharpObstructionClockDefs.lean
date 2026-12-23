import SharpObstructionDefs
import SharpControlSegments

/-! In the suspension the observable uses only a single evaluation
of the moving polynomial at each value of the clock. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
open Control.Period (H)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {d p : ℕ}

def tick (G : Model d) (x : Vec (Control.Period.dim G)) : ℝ := (Control.Period.read G x).t

def atTime (G : Model d) (t : ℝ) (x : Vec (Control.Period.dim G)) : Vec d :=
  (Control.Period.read G x).value t

def LocalTest (G : Model d) (F : Regular.Readout (H G)) : Prop :=
  ∀ a b, tick G b = 0 → atTime G (Int.fract (tick G a)) b = 0 →
    F ((H G).project ((H G).mul b a)) = F ((H G).project a)

def Ticking [NeZero p] (G : Model d) (g : Cycle (H G) p) : Prop :=
  ∃ z : ℤ, tick G (g.path 1) = 1/(p:ℝ) + z

def JointFree {G : Model d} (u : ∀ p : ℕ, [NeZero p] → Cycle G p) : Prop :=
  ∀ l, Horizontal G l → ∀ c : ℤ, ∃ P : ℕ,
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ¬∃ z : ℤ, Vertical.pairing l ((u p).path 1) + (c:ℝ)/p = z

theorem JointFree.free {G : Model d} {u : ∀ p : ℕ, [NeZero p] → Cycle G p}
    (h : JointFree u) : Free u := by
  intro l hl
  simpa using h l hl 0

end Cyclic.Sharp.Obstruction
end
