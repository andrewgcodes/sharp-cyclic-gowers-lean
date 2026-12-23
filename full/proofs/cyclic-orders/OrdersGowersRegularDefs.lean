import OrdersHaarDefs
import OrdersControlTransferDefs

/-!
Finite-test regularity on prime cyclic groups. The tests and accuracy
are prescribed for every compact family before regularity selects a
finite list. The residual is controlled only in the uniformity norm.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}


def correlation {X : Type} [Fintype X] (f g : X → ℂ) :=
  𝔼 x, f x * conj (g x)

def pull (G : Model d) (u : ZMod p → Vec d) (F : G.Readout) :=
  fun x => F (G.project (u x))

def empirical (s : ℕ) [NeZero p] (f : ZMod p → ℂ) :=
  Gowers.mixed (fun _ : Vertex s => f)

structure Stage (s : ℕ) where
  d : ℕ
  G : Model d
  step : G.step = s-1
  family : Set G.Readout
  compact : IsCompact family
  unit : ∀ F ∈ family, ∀ x, ‖F x‖ ≤ 1

structure Demand (A : Stage s) where
  tol : ℝ
  pos : 0 < tol
  points : Finset (A.G.Readout × A.G.Readout)
  cubes : Finset A.G.Readout

structure Balanced {A : Stage s} [NeZero p] (D : Demand A) (u : ZMod p → Vec A.d) : Prop where
  point : ∀ b ∈ D.points,
    ‖A.G.pairing b.1 b.2 - correlation (pull A.G u b.1) (pull A.G u b.2)‖ ≤ D.tol
  cube : ∀ F ∈ D.cubes, ‖A.G.meanCube s F - empirical s (pull A.G u F)‖ ≤ D.tol

def Regularity (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ∀ A : Stage s, Demand A,
    ∃ (T : Finset (Stage s)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∃ A ∈ T, ∃ F ∈ A.family, ∃ u : ZMod p → Vec A.d, A.G.Polynomial u ∧ Balanced (D A) u ∧
      ∃ e r : ZMod p → ℂ, (∀ x, f x = pull A.G u F x + e x + r x) ∧
        (𝔼 x, ‖e x‖) ≤ ε ∧ Gowers.U s r ≤ (D A).tol

lemma empirical_pow (s : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    ‖empirical s f‖ = Gowers.U s f ^ (2^s) :=
  (Gowers.U_pow_norm _ _).symm

#print axioms empirical_pow

end Cyclic.Orders.Nil.Regular
end
