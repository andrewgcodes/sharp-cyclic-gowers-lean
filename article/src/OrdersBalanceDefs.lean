import OrdersGowersRegularDefs
import OrdersNetworkHaar
import SharpDenomVerticalJacobi

/-! Leading-character tests at an arbitrary filtration length. The
integer label vanishes on commutators of the indicated total weight. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open MeasureTheory Sharp.Vertical
open Sharp (Z)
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
  le : k ≤ G.step
  l : Z d
  ne : l ≠ 0
  support : ∀ i, G.w i ≠ k → l i = 0
  kills : ∀ i j, G.w i + G.w j = k → pairing l (G.comm (axis i 1) (axis j 1)) = 0

def lead {d : ℕ} : ℕ → (ℤ → Vec d) → Vec d
  | 0, g => g 0
  | k+1, g => lead k (fun n => g (n+1) - g n)

def Test.value (L : Test G) (g : ℤ → Vec d) : ℝ := pairing L.l (lead L.k g)
def Test.hit (L : Test G) (g : ℤ → Vec d) : Prop := ∃ m : ℤ, L.value g = m
def Avoid (T : Finset (Test G)) (g : ℤ → Vec d) := ∀ L ∈ T, ¬L.hit g

def Cycle.rep [NeZero p] (g : Cycle G p) (x : ZMod p) := g.path x.val
def Cycle.mean [NeZero p] (g : Cycle G p) (F : G.Readout) :=
  𝔼 x, F (G.project (g.rep x))

def Distributed (G : Model d) : Prop :=
  ∀ (F : G.Readout) (ε : ℝ), 0 < ε →
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path → ‖g.mean F - ∫ y, F y ∂G.haar‖ ≤ ε

def Counts (G : Model d) (s : ℕ) : Prop :=
  ∀ (F : G.Readout) (ε : ℝ), 0 < ε →
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path →
        ‖Regular.empirical s (Regular.pull G g.rep F) - G.meanCube s F‖ ≤ ε

def cost (G : Model d) := ∑ i, G.w i

def Reduction : Prop := ∀ {d} {G : Model d} (L : Test G),
  ∃ (e : ℕ) (H : Model e) (π : H.Hom G) (P : ℕ),
    H.step = G.step ∧ cost H < cost G ∧ Continuous π.toFun ∧
      ∀ p [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p, L.hit g.path →
        ∃ g' : Cycle H p, ∀ n : ℤ, G.EquivMod (g.path n) (π.toFun (g'.path n))

theorem Cycle.polynomial [NeZero p] (g : Cycle G p) : G.Polynomial g.rep := by
  intro a x h
  refine ⟨_,g.curve.cube x.val (fun i => (h i).val),fun w => g.periodic _ _ ?_⟩
  simp [affine]

end Cyclic.Orders.Nil.Balance
end
