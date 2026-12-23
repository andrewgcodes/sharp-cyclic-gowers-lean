import SharpBalanceDefs
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Pure modes for the last active weight of an ordered model. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Vertical UnitAddTorus
set_option autoImplicit false
variable {d : ℕ}

def Pure (G : Model d) (k : ℕ) (l : Z (count G k)) (F : Regular.Readout G) :=
  ∀ (b : Vec (count G k)) (x : G.Space),
    F (G.leftAction (lift G k b) x) = mFourier l (Ext.torus b) * F x

def PureSmall (G : Model d) (k : ℕ) : Prop :=
  ∀ {l : Z (count G k)}, l ≠ 0 → ∀ F : Regular.Readout G, Pure G k l F →
    ∀ ε : ℝ, 0 < ε → ∃ (T : Finset (Test G)) (P : ℕ),
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
        ∀ g : Cycle G p, Avoid T g.path → ‖g.mean F‖ ≤ ε

def DegreeDistributed (k : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Model d), degree G k → Distributed G

end Cyclic.Sharp.Balance
