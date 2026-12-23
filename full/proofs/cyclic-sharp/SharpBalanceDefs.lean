import SharpDenomVertical
import SharpRegularDefs
import CoordCube

/-! Leading-character tests for polynomial cycles of prime period.
The weight-k test kills commutators of total filtration weight k.
Lower-weight terms in the same coordinate are allowed. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

def degree (G : Model d) (k : ℕ) := ∀ i, G.w i ≤ k

structure Cycle (G : Model d) (p : ℕ) where
  path : ℤ → Vec d
  curve : G.Curve path
  zero : path 0 = 0
  periodic : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (path x) (path y)

structure Test (G : Model d) where
  k : ℕ
  pos : 1 ≤ k
  le : k ≤ 3
  l : Z d
  ne : l ≠ 0
  support : ∀ i, G.w i ≠ k → l i = 0
  kills : ∀ i j, G.w i + G.w j = k → pairing l (G.comm (axis i 1) (axis j 1)) = 0

def lead (k : ℕ) (g : ℤ → Vec d) : Vec d :=
  match k with
  | 1 => g 1 - g 0
  | 2 => g 2 - (2:ℝ) • g 1 + g 0
  | 3 => g 3 - (3:ℝ) • g 2 + (3:ℝ) • g 1 - g 0
  | _ => 0

def Test.value (L : Test G) (g : ℤ → Vec d) : ℝ := pairing L.l (lead L.k g)
def Test.hit (L : Test G) (g : ℤ → Vec d) : Prop := ∃ m : ℤ, L.value g = m
def Avoid (T : Finset (Test G)) (g : ℤ → Vec d) := ∀ L ∈ T, ¬L.hit g

def Cycle.rep [NeZero p] (g : Cycle G p) (x : ZMod p) := g.path x.val
def Cycle.mean [NeZero p] (g : Cycle G p) (F : Regular.Readout G) :=
  𝔼 x, F (G.project (g.rep x))

def Distributed (G : Model d) : Prop :=
  ∀ (F : Regular.Readout G) (ε : ℝ), 0 < ε →
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path → ‖g.mean F - ∫ y, F y ∂G.haar‖ ≤ ε

def Counts (G : Model d) : Prop :=
  ∀ (F : Regular.Readout G) (ε : ℝ), 0 < ε →
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path →
        ‖Regular.empiricalFour (Regular.pull G g.rep F) - Regular.fourth G F‖ ≤ ε

def cost (G : Model d) := ∑ i, G.w i

end Cyclic.Sharp.Balance
end
