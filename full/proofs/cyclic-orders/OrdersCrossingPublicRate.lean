import OrdersCrossingRates

/-! Use one constant for the ambient threshold, the
signed exponent and the dependence on the sampled
public corners of the selected graph. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}
variable {A n m : ℕ}
open Arity


def publicRate (d A : ℕ) := rate (d+1) (initialRate d A) (A*2^(d+1))

theorem public_scale (d A : ℕ) (hn : 1 ≤ n) :
    sweepCost d A n ≤ publicRate d A*n ∧
    totalFactor (d+1) (initialRate d A*n) (width d A n) ≤ 2^(publicRate d A*n) ∧
    sweepSize d A n ≤ 2^(publicRate d A*n^2) :=
  total_scale (M:=initialRate d A) (A:=A*2^(d+1)) (d+1) hn le_rfl le_rfl

open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {d : ℕ} {I : Type} {F : ZMod p → ℝ}
variable {V : I → X p (d+1) → ZMod p → ℂ} {j : ℕ} {b : ZMod p} {c : X p (d+1)}

theorem public_bounds (hn : 1 ≤ n) (ht : PublicTest d A n F V j b c) :
    ∃ s : History p, s.length = d+1 ∧ ∃ g : X p (d+2) → ℂ, Bdd g ∧
      eps (publicRate d A*n) ≤ (𝔼 v, avg (fun x => (F x:ℂ)) v * conj (g v)).re ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ v w, pullCalls s (initialRate d A*n) (width d A n)
        (fun x y => ∀ i, ‖cornerList V j b c i x - cornerList V j b c i y‖ ≤ δ) v w →
        ‖g v-g w‖ ≤ (2:ℝ)^(publicRate d A*n)*δ := by
  obtain ⟨s,hlen,g,hg,hs,hread⟩ := ht
  obtain ⟨ha,hb,_⟩ := public_scale d A hn
  refine ⟨s,hlen,g,hg,(eps_le ha).trans hs,?_⟩
  intro δ hδ v w he
  exact (hread δ hδ v w he).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hδ)

#print axioms public_scale
#print axioms public_bounds

end Cyclic.Orders.Joint.Crossing
end
