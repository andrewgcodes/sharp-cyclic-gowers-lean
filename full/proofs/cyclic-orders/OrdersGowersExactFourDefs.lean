import OrdersNearFourDefs
import OrdersBracketNearFourDefs
import GowersGraph

/-! Measured second-derivative frequencies. The test is linear in
the active displacement. The tolerance sees both kinds of coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r : ℕ}

abbrev Tri (m : ℕ) := Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ

def Congruent (γ : Fin m → ZMod p) (y : ZMod p) (v : Vec m) : Prop :=
  ∀ i, ∃ z : ℤ, v i - ((γ i*y).val:ℝ)/p = z

def Tracks (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (B : ℝ) (V : Vec m → ℝ)
    (ξ : ZMod p) : Prop :=
  ∀ (y : ZMod p) (l : Vec m) (v : Vec r), Congruent γ y l → Congruent χ y v →
    ∃ i : ℤ, |(ξ.val:ℝ)*y.val/p - V l - i| ≤ B * max ‖l‖ ‖v‖

def mass [NeZero p] (f : ZMod p → ℝ) (h : ZMod p × ZMod p) (P : ZMod p → Prop) :=
  ∑ ξ : ZMod p, if P ξ then freqMass f ![h.1,h.2] ξ else 0

def edge (Z : ZMod p → Vec m) (s h : ZMod p) := Z (s+h) - Z s

structure Packet [NeZero p] (n : ℕ) (f : ZMod p → ℝ)
    (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
    (Z : ZMod p → Vec m) (T : Tri m) (s₁ s₂ : ZMod p) (E : ZMod p × ZMod p → Prop) : Prop where
  lifts : Lifts n Z
  stable : StableGrid n Z
  char : ∀ x, Congruent γ x (Z x)
  clock : ∃ i, γ i = 1
  symm : ∀ a b c, T a b c = T a c b
  popular : eps n ≤ Cube.pr E
  measured : ∀ h, E h → eps n ≤ mass f h
    (Tracks γ χ (2^n) (fun l => T l (edge Z s₁ h.1) (edge Z s₂ h.2)))

end Cyclic.Orders.NearFour.Exact
end
