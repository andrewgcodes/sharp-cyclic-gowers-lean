import OrdersCrossingScoreChange

/-! The value at the fixed shift and the new coefficient
vector have a common stability estimate. The exponent can
enter linearly because the weights are normalized. -/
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


lemma fitted_at (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (t q : ZMod p) :
    regressed A c T N B d t q = ∑ i,
      aligned B (nextScore A c T N d t) i * columns A t d.2.2.1 i q := rfl

set_option maxHeartbeats 800000 in
theorem next_coeff_change [Nonempty I] [NeZero T] [NeZero N]
    (ha : ∀ i x, Bdd (A i x)) (hc : ∀ y, budget (c y))
    (ha' : ∀ i x, Bdd (A' i x)) (hc' : ∀ y, budget (c' y))
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hq : ∀ i, ‖columns A t d.2.2.1 i q - columns A' t' d.2.2.1 i q‖ ≤ δ)
    (hd : ∀ i (l : Fin N), ‖columns A t d.2.2.1 i (site d.2.2.2.2.2 l) -
      columns A' t' d.2.2.1 i (site d.2.2.2.2.2 l)‖ ≤ δ)
    (he : rowsClose T N d (blend A c) (blend A' c') t t' ε) :
    (∑ i, ‖nextCoeff A c T N B d q t i - nextCoeff A' c' T N B d q t' i‖) ≤
      2*(4*B+1)*(δ+(ε+ε)) + δ := by
  have hs := next_score_change ha hc ha' hc' hd he
  have h₁ := next_score_bdd (T:=T) (N:=N) ha hc d t
  have h₂ := next_score_bdd (T:=T) (N:=N) ha' hc' d t'
  have hw := aligned_change B h₁ (add_nonneg hδ (add_nonneg hε hε)) hs
  have hm := aligned_budget B h₂
  have hx : ‖regressed A c T N B d t q - regressed A' c' T N B d t' q‖ ≤
      (4*B+1)*(δ+(ε+ε)) + δ := by
    rw [fitted_at,fitted_at]
    exact combination_change (z:=fun i => columns A t d.2.2.1 i q)
      (w:=fun i => columns A' t' d.2.2.1 i q) hm (fun i => columns_bdd ha t d.2.2.1 i q)
      hw hδ hq
  refine (anchor_change hm (regressed_bdd ha hc d t q) hw hx).trans_eq ?_
  ring

#print axioms fitted_at
#print axioms next_coeff_change

end Cyclic.Orders.Joint.Crossing
end
