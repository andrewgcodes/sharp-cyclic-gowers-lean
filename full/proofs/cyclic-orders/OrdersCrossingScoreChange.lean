import OrdersCrossingSites

/-! Compare scores for two sets of entries and
coefficients at different first arguments. The sample
sites and shifts remain identical. -/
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


def rowsClose (T N : ℕ) (d : Draw p) (g g' : ZMod p → ZMod p → ℂ)
    (t t' : ZMod p) (ε : ℝ) :=
  ∀ (l : Fin N) (a : Fin T),
    ‖g (t+d.1) (sampleSite d l a) - g' (t'+d.1) (sampleSite d l a)‖ ≤ ε ∧
    ‖g d.1 (sampleSite d l a+d.2.1) - g' d.1 (sampleSite d l a+d.2.1)‖ ≤ ε

theorem next_score_change [NeZero T] [NeZero N]
    (ha : ∀ i x, Bdd (A i x)) (hc : ∀ y, budget (c y))
    (ha' : ∀ i x, Bdd (A' i x)) (hc' : ∀ y, budget (c' y))
    (hd : ∀ i (l : Fin N), ‖columns A t d.2.2.1 i (site d.2.2.2.2.2 l) -
      columns A' t' d.2.2.1 i (site d.2.2.2.2.2 l)‖ ≤ δ)
    (he : rowsClose T N d (blend A c) (blend A' c') t t' ε) (i : I × I) :
    ‖nextScore A c T N d t i - nextScore A' c' T N d t' i‖ ≤ δ + (ε + ε) := by
  unfold nextScore
  refine scores_change (columns_bdd ha' t' d.2.2.1)
    (isolate_bdd _ (shifted_bdd _ (blend_bdd ha hc) t d.1 d.2.1) _ _) i (hd i) ?_
  intro l
  refine filter_change fun a => ?_
  exact shifted_change (blend_bdd ha hc) (blend_bdd ha' hc') (he l a).1 (he l a).2

#print axioms next_score_change

end Cyclic.Orders.Joint.Crossing
end
