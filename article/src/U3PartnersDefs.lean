import CubeHierarchy
import GowersCorrelation
import Mathlib.Combinatorics.Additive.Energy

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

def graph (D : Finset (ZMod p)) (f : ZMod p → V) :=
  D.image (fun x => (x,f x))

def InBox (b : ℕ) (γ : Fin d → ZMod p) (x : ZMod p) : Prop :=
  ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^b) ∧ x = ∑ i, z i • γ i

def Good (b : ℕ) (D : Finset (ZMod p)) (f : ZMod p → V)
    (γ : Fin d → ZMod p) (ν : ZMod p → V → ℝ) : Prop :=
  (∀ x v, 0 ≤ ν x v) ∧
  (∀ x, ∑ v ∈ D.image f, ν x v = 1) ∧
  (1/2^b ≤ 𝔼 x, if x ∈ D then ν x (f x) else 0) ∧
  ∀ x y (r : ℝ), 0 ≤ r → (∀ i, ‖chi (γ i) x - chi (γ i) y‖ ≤ r) →
    ∑ v ∈ D.image f, |ν x v - ν y v| ≤ 2^b*r

def Statement : Prop := ∀ a : ℕ, ∃ (b : ℕ) (θ : ℕ → ℕ),
  ∀ {n p : ℕ} [NeZero p] {V : Type} [AddCommGroup V] [DecidableEq V],
    2 ≤ n → p.Prime → θ n < p → ∀ (D : Finset (ZMod p)) (f : ZMod p → V),
    (p:ℝ)/2^(a*n) ≤ len D → len (D.image f) ≤ 2^(a*n^2) →
    len (graph D f + graph D f) ≤ 2^(a*n)*len D →
    ∃ d ≤ b*n, ∃ (γ : Fin d → ZMod p) (ν : ZMod p → V → ℝ), Good (b*n) D f γ ν

end Cyclic.U3.Predict
end
