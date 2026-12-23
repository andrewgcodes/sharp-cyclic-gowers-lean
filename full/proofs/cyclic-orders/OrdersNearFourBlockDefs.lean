import OrdersControlNearFourDefs
import OrdersGowersNormalizeDefs
import OrdersDescentNearFourDefs

/-! A block readout is only tested on the support of the cutoff.
The same linear orbit controls changes of the cutoff and the readout.
Keeping these estimates separate allows products on one block. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers Gowers.Glue
open Sharp (eps)
open scoped NNReal ComplexConjugate BigOperators
set_option autoImplicit false

def Block {p : ℕ} [NeZero p] (D n : ℕ) (g : ZMod p → ℂ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ d ≤ D, ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
      ∃ a, G.Linear N a ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow a i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^n * G.dist (G.orbit a x) (G.orbit a y) ∧
        |cutoff (x-t)| * ‖g (blockIndex p t q.val x) - g (blockIndex p t q.val y)‖ ≤
          (2:ℝ)^n * G.dist (G.orbit a x) (G.orbit a y)

def Track {p : ℕ} [NeZero p] (b t C : ℕ) (g : ZMod p → ℂ) :=
  Block (C*t^(2*(b+1))) (C*t^b) g

def Compile (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {t p k : ℕ} [NeZero p],
    2 ≤ t → 1 ≤ k → k ≤ 3 → ∀ {g : X p k → ℝ}, unit g →
    Parallel p k (A*t^(b+1)) ((2:ℝ)^(A*t^b)) g →
    ∀ (a : X p k) (φ : ZMod p →+ X p k), Track b t C (fun x => ↑(g (a+φ x)))

def PrimeAt (s b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ},
      Bdd f → eps (A*t^b) ≤ U s f →
      ∃ g, Track b t C g ∧ Bdd g ∧ eps (C*t^b) ≤ corr f g

def Dyadic (b e : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → eps (t^b) ≤ Gowers.U 4 f →
    Normalization.Output 3 (C*t^e) f (eps (C*t^b))

def Inverse (b : ℕ) := Dyadic b (2*(b+1))

end Cyclic.Orders.NearFour
end
