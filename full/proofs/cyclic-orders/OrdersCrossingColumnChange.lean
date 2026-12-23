import OrdersCrossingAnchor

/-! The only calls to the old public table have a fixed
second argument or one moving with the old pivot. At each
call the first argument is unchanged in the comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
variable {A' : I → ZMod p → ZMod p → ℂ} {c' : ZMod p → I → ℂ}
variable {t t' : ZMod p} {d : Draw p}
variable {q : ZMod p}


omit [Fintype I] in
lemma column_change (ha : ∀ i x, Bdd (A i x)) (ha' : ∀ i x, Bdd (A' i x))
    {u y : ZMod p}
    (h₁ : ∀ i, ‖A i y (u+t) - A' i y (u+t')‖ ≤ δ)
    (h₂ : ∀ i, ‖A i y u - A' i y u‖ ≤ δ) (i : I × I) :
    ‖columns A t u i y - columns A' t' u i y‖ ≤ δ + δ :=
  paired_change (ha _ _ _) (ha' _ _ _) (h₁ i.1) (h₂ i.2)

omit [Fact (Nat.Prime p)] in
lemma blend_change (ha : ∀ i x, Bdd (A i x)) (hc' : ∀ y, budget (c' y))
    {x x' y : ZMod p} (hδ : 0 ≤ δ)
    (hd : ∀ i, ‖A i x y - A' i x' y‖ ≤ δ)
    (he : (∑ i, ‖c y i - c' y i‖) ≤ ε) :
    ‖blend A c x y - blend A' c' x' y‖ ≤ ε + δ :=
  combination_change (z:=fun i => A i x y) (w:=fun i => A' i x' y)
    (hc' y) (fun i => ha i x y) he hδ hd

#print axioms column_change
#print axioms blend_change

end Cyclic.Orders.Joint.Crossing
end
