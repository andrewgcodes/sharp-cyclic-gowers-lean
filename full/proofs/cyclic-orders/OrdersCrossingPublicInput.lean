import OrdersCrossingPrivateIndex
import OrdersArityInitial

/-! Fix the private vertex indices only in the hypothesis
on the initial pairing. The comparison that survives all
rotations uses every public entry at the sampled points. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


def width (d A n : ℕ) := (A*2^(d+1))*n^2

def sweepSize (d A n : ℕ) := requiredSize (d+1) (initialRate d A*n) (width d A n)

def sweepCost (d A n : ℕ) := finalCost (d+1) (initialRate d A*n)

def PublicTest {I : Type} (d A n : ℕ) (F : ZMod p → ℝ)
    (V : I → X p (d+1) → ZMod p → ℂ) (j : ℕ) (b : ZMod p) (c : X p (d+1)) : Prop :=
  ∃ s : History p, s.length = d+1 ∧ ∃ g : X p (d+2) → ℂ, Bdd g ∧
    eps (sweepCost d A n) ≤ (𝔼 v, avg (fun x => (F x:ℂ)) v * conj (g v)).re ∧
    ReadsTable (fun v i => cornerList V j b c i v) s (initialRate d A*n) (width d A n) g

theorem from_corners {I : Type} [Fintype I] {A : ℕ} (hf : Gowers.Glue.unit F)
    (V : I → X p (d+1) → ZMod p → ℂ) (a : X p (d+1) → I)
    (j : ℕ) (b : ZMod p) (c : X p (d+1))
    (hc : Fintype.card (Word (d+1) → I) ≤ 2^(width d A n))
    (hb : ∀ i, Bdd (cornerList V j b c i))
    (hp : sweepSize d A n ≤ p)
    (hs : eps (initialRate d A*n) ≤
      (𝔼 v, avg (fun x => (F x:ℂ)) v * conj (privateTest V a j b c v)).re) :
    PublicTest d A n F V j b c := by
  have hf' : Bdd (fun x => (F x:ℂ)) := by
    intro x
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (hf x)
  exact eliminate_choice (m:=initialRate d A*n) (J:=width d A n)
    hf' (cornerList V j b c) hb (cornerIndex a c) hc hp hs

#print axioms from_corners

end Cyclic.Orders.Joint.Crossing
end
