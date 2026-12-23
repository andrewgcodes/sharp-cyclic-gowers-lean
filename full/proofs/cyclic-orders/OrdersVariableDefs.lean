import OrdersGowersAgreementDefs
import OrdersCommonDefs
import OrdersMomentsFaces
import ShortLiftCompression

/-! Moments of a vertex expansion in which the readout may vary
across the cubes. All operations take place in one additive group. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def moment (A : Params k H → Word k → V) (u : Word k) (c : Params k H) :=
  ∑ w : Word k, if u ⊆ w then A c w else 0

def TestEq (B : Balls V) (D : ℕ) (a : Word k → Params k H → V) (i : Fin k)
    (c : Params k H) (b : H) (u : Word k) : Prop :=
  if i ∈ u then B.near D (a u (grow i c b) - a u (tail i c b)) ∧
    B.near D (a u (grow i c b) - a u c - a (u.erase i) (tail i c b))
  else B.near D (a u (grow i c b) - a u c - a u (tail i c b))

structure MetricLaws [Fintype H] (B : Balls V) (D : ℕ) (a : Word k → Params k H → V)
    (j : ℕ) (η : ℝ) : Prop where
  split : ∀ i, Cube.pr (fun z : Params k H × H =>
    ¬∀ u, u.card ≤ j → TestEq B D a i z.1 z.2 u) ≤ η
  perm : ∀ σ : Equiv.Perm (Fin k), Cube.pr (fun c : Params k H =>
    ¬∀ u : Word k, u.card ≤ j →
      B.near D (a u (c.1 ∘ σ,c.2) - a (u.map σ.toEmbedding) c)) ≤ η

def Choice (j L : ℕ) (T : H → H → ℝ) : Prop :=
  ∃ S : Finset (H → ℝ), S.card ≤ 2^L ∧ (∀ f ∈ S, NP j L f) ∧ ∀ x, T x ∈ S

def Layered (k j L : ℕ) (A : H → Prop) (q : H → ℝ) : Prop :=
  ∃ (N : H → ℝ) (T : H → H → ℝ), NP (k-1) L N ∧ Choice j L T ∧
    ∀ x, A x → q x = N x + T x x

def MixedExpansion [Fintype H] (k j L : ℕ) (η : ℝ) (g : H → ℝ) : Prop :=
  ∃ d ≤ L, ∃ P : Fin d → H → ℝ, (∀ i, NP j L (P i)) ∧
    ∃ S : Finset (H → ℝ), S.card ≤ 2^L ∧ (∀ f ∈ S, NP (j-1) L f) ∧
      Cube.pr (fun c : Params k H => ¬ ∃ (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ),
        (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ (∀ w, f w ∈ S) ∧
        alt (fun w => g (slot w c)) =
          ∑ w, ((∑ i, (z w i:ℝ) * P i (slot w c)) + f w (slot w c))) ≤ η

end Cyclic.Orders.Agreement
end
