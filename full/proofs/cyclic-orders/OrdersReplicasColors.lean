import OrdersStackPair
import OrdersRectNearFourTags

/-! Inside the retained set keep one pair of additive
defect indices at the two stages of the triple sum. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


abbrev Colour (n : ℕ) := Idx n × Idx n
def colour (F : Family n W e f) (x : Trio I) : Colour n :=
  (F.id x.1 x.2.1, F.id (x.1+x.2.1) x.2.2)
def selected (c : Colour n) (x : Trio I) :=
  (D.S x.1 ∧ D.S x.2.1 ∧ D.S x.2.2) ∧ colour F x = c

lemma choose : ∃ c, eps (3*(1+n*9)+2*n) ≤ pr (selected D c) := by
  let R (x : Trio I) := D.S x.1 ∧ D.S x.2.1 ∧ D.S x.2.2
  let a := 1+n*9
  have hR : eps (a+(a+a)) ≤ pr R := by
    rw [Drop.eadd a (a+a),Drop.eadd a a,show pr R = pr D.S * pr (fun y : I × I =>
      D.S y.1 ∧ D.S y.2) from Drop.indep D.S (fun y : I × I => D.S y.1 ∧ D.S y.2),
      Drop.indep D.S D.S]
    exact mul_le_mul D.pop (mul_self_le_mul_self (Drop.epos a).le D.pop)
      (mul_nonneg (Drop.epos _).le (Drop.epos _).le) (Cube.pr_range _).1
  have hi : Fintype.card (Colour n) ≤ 2^(2*n) := by
    simp [Colour,Idx,two_mul,pow_add]
  obtain ⟨c,h⟩ := Drop.freeze R (colour F) hi hR
  rw [show a+(a+a)=3*(1+n*9) by unfold a;omega] at h
  exact ⟨c,h⟩

#print axioms choose
end Cyclic.Orders.Joint.Replicas
end
