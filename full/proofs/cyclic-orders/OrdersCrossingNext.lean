import OrdersCrossingUpdate

/-! The new list has one entry per pair. Its coefficients
use only the numerical samples and the value at the fixed
shift. The new live argument occurs only in the list. -/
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
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


def nextList (A : I → ZMod p → ZMod p → ℂ) (d : Draw p) (q : ZMod p)
    (i : I × I) (y t : ZMod p) := columns A t d.2.2.1 i (q+y)

def nextScore (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (T N : ℕ) (d : Draw p) (t : ZMod p) :=
  let a := d.2.2.2
  scores (columns A t d.2.2.1)
    (isolate (shifted (blend A c) t d.1 d.2.1) T a.1 a.2.1) N a.2.2

def nextCoeff (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (q t : ZMod p) (i : I × I) :=
  aligned B (nextScore A c T N d t) i * conj (regressed A c T N B d t q)

omit [Fintype I] in
lemma next_list_bdd (ha : ∀ i x, Bdd (A i x)) (d : Draw p) (q : ZMod p)
    (i : I × I) (y : ZMod p) : Bdd (nextList A d q i y) :=
  fun t => columns_bdd ha t d.2.2.1 i (q+y)

lemma next_score_bdd [NeZero T] [NeZero N] (ha : ∀ i x, Bdd (A i x))
    (hc : ∀ y, budget (c y)) (d : Draw p) (t : ZMod p) : Bdd (nextScore A c T N d t) :=
  scores_bdd (T:=N) (columns_bdd ha t d.2.2.1)
    (isolate_bdd _ (T:=T) (shifted_bdd _ (blend_bdd ha hc) t d.1 d.2.1)
      d.2.2.2.1 d.2.2.2.2.1) d.2.2.2.2.2

lemma next_budget [Nonempty I] [NeZero T] [NeZero N] (ha : ∀ i x, Bdd (A i x))
    (hc : ∀ y, budget (c y)) (d : Draw p) (q t : ZMod p) :
    budget (nextCoeff A c T N B d q t) := by
  unfold budget
  simp only [nextCoeff,norm_mul,Complex.norm_conj,← sum_mul]
  exact mul_le_one₀ (aligned_budget B (next_score_bdd (T:=T) (N:=N) ha hc d t))
    (norm_nonneg _) (regressed_bdd ha hc d t q)

theorem next_blend (d : Draw p) (q t y : ZMod p) :
    recenter (regressed A c T N B d) q t y =
      blend (nextList A d q) (nextCoeff A c T N B d q) y t := by
  rw [recenter,blend]
  change (∑ i, aligned B (nextScore A c T N d t) i * nextList A d q i y t) *
    conj (regressed A c T N B d t q) = _
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

#print axioms next_list_bdd
#print axioms next_score_bdd
#print axioms next_budget
#print axioms next_blend

end Cyclic.Orders.Joint.Crossing
end
