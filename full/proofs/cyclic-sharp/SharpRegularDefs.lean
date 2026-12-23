import SharpRegularError
import SharpCoordHaarDefs
import SharpControl

/-!
# Interfaces for transfer from Haar cubes to prime cycles

The decomposition below asks for finitely many moment tests on points
and four-cubes. They may be specified separately on every compact model
before the finite list of stages is returned. This is the use of balance
in the degree-three regularity theorem.
-/
noncomputable section
namespace Cyclic.Sharp.Regular
open Coord Transfer MeasureTheory Finset
open scoped BigOperators ComplexConjugate Classical
set_option autoImplicit false

variable {d p : ℕ} [NeZero p]

abbrev Readout (G : Model d) := C(G.Space,ℂ)

def observe (G : Model d) (F : Readout G) : Source :=
  ⟨d,G,fun x => F (G.project x)⟩

def pointPair (G : Model d) (F Ψ : Readout G) : ℂ :=
  ∫ x, F x * conj (Ψ x) ∂G.haar

def fourth (G : Model d) (F : Readout G) : ℂ :=
  ∫ x, ∏ w : Vertex 4, Gowers.twist w.card (F (x w)) ∂G.haarFour

def pull (G : Model d) (u : ZMod p → Vec d) (F : Readout G) :=
  fun x => F (G.project (u x))

def empiricalFour (g : ZMod p → ℂ) :=
  Gowers.mixed (fun _ : Vertex 4 => g)

structure Stage where
  d : ℕ
  G : Model d
  family : Set (Readout G)
  compact : IsCompact family
  unit : ∀ F ∈ family, ∀ x, ‖F x‖ ≤ 1

structure Demand (s : Stage) where
  tol : ℝ
  pos : 0 < tol
  points : Finset (Readout s.G × Readout s.G)
  cubes : Finset (Readout s.G)

structure Balanced {s : Stage} (D : Demand s) (u : ZMod p → Vec s.d) : Prop where
  point : ∀ t ∈ D.points,
    ‖pointPair s.G t.1 t.2 - pairing (pull s.G u t.1) (pull s.G u t.2)‖ ≤ D.tol
  cube : ∀ F ∈ D.cubes,
    ‖fourth s.G F - empiricalFour (pull s.G u F)‖ ≤ D.tol

/-- Prime-order, finite-test specialization of Candela–Szegedy
regularity and the toral criterion, in ordered coordinates.
The residual is only required to take values in the disk of radius two. -/
def Regularity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ∀ s : Stage, Demand s,
    ∃ (models : Finset Stage) (P : ℕ), ∀ (p : ℕ) [NeZero p],
      Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∃ s ∈ models, ∃ F ∈ s.family, ∃ u : ZMod p → Vec s.d,
        s.G.Polynomial u ∧ Balanced (D s) u ∧
        ∃ e r : ZMod p → ℂ, (∀ x, f x = pull s.G u F x + e x + r x) ∧
          (𝔼 x, ‖e x‖) ≤ ε ∧ (∀ x, ‖r x‖ ≤ 2) ∧ Gowers.U 4 r ≤ (D s).tol

/-- A Haar-side test with a fixed realization on integer curves. -/
def HaarTests : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {d : ℕ} (G : Model d) (F : Readout G),
    (∀ x, ‖F x‖ ≤ 1) → eps n ^ 16 ≤ ‖fourth G F‖ →
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover (C*n^2) ∧
      eps (C*n) ≤ ‖pointPair G F Ψ‖

lemma empirical_pow (g : ZMod p → ℂ) : ‖empiricalFour g‖ = Gowers.U 4 g ^ 16 :=
  (Gowers.U_pow_norm _ _).symm

lemma balance_high {s : Stage} {D : Demand s} {u : ZMod p → Vec s.d} (hb : Balanced D u)
    {F : Readout s.G} (hF : F ∈ D.cubes) {δ : ℝ} (hδ : 0 < δ)
    (ht : D.tol ≤ (δ/8)^16) (h : δ/4 ≤ Gowers.U 4 (pull s.G u F)) :
    (δ/8)^16 ≤ ‖fourth s.G F‖ := by
  have hh := (norm_sub_norm_le (empiricalFour (pull s.G u F)) (fourth s.G F))
  rw [norm_sub_rev,empirical_pow] at hh
  have h1 := pow_le_pow_left₀ (by positivity) h 16
  have h2 : 2 * (δ/8)^16 ≤ (δ/4)^16 := by
    rw [div_pow,div_pow]
    linarith [show 0 ≤ δ^16 by positivity]
  linarith [(hb.cube _ hF).trans ht]

#print axioms balance_high
end Cyclic.Sharp.Regular
