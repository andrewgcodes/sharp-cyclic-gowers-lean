import OrdersCrossingHitWeight

/-! The coefficients of the list may depend on the second
argument. They omit the first, so transposition makes them
constant in the Fourier variable. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {α η : ℝ}
variable {I : Type} [Fintype I]


def budget (c : I → ℂ) := (∑ i, ‖c i‖) ≤ 1

def blend (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (x y : ZMod p) := ∑ i, c y i * A i x y

def columns (A : I → ZMod p → ZMod p → ℂ) (t u : ZMod p) (i : I × I)
    (y : ZMod p) := A i.1 y (u+t) * conj (A i.2 y u)

def columnCoeff (c : ZMod p → I → ℂ) (t u : ZMod p) (i : I × I) :=
  c (u+t) i.1 * conj (c u i.2)

omit [NeZero p] in
lemma blend_bdd {A : I → ZMod p → ZMod p → ℂ} (ha : ∀ i x, Bdd (A i x))
    {c : ZMod p → I → ℂ} (hc : ∀ y, budget (c y)) (x : ZMod p) :
    Bdd (blend A c x) := by
  intro y
  refine (norm_sum_le _ _).trans (le_trans ?_ (hc y))
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha i x y)

omit [NeZero p] [Fintype I] in
lemma columns_bdd {A : I → ZMod p → ZMod p → ℂ} (ha : ∀ i x, Bdd (A i x))
    (t u : ZMod p) (i : I × I) : Bdd (columns A t u i) := by
  intro y
  rw [columns,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (ha _ _ _) (norm_nonneg _) (ha _ _ _)

omit [NeZero p] in
lemma columns_budget {c : ZMod p → I → ℂ} (hc : ∀ y, budget (c y)) (t u : ZMod p) :
    budget (columnCoeff c t u) := by
  unfold budget
  rw [Fintype.sum_prod_type]
  simp only [columnCoeff,norm_mul,Complex.norm_conj,← mul_sum,← sum_mul]
  exact mul_le_one₀ (hc _) (sum_nonneg fun _ _ => norm_nonneg _) (hc _)

omit [NeZero p] in
lemma columns_expand (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (t u y : ZMod p) :
    transposed (blend A c) t u y = ∑ i, columnCoeff c t u i * columns A t u i y := by
  rw [Fintype.sum_prod_type]
  simp only [transposed,blend,map_sum,map_mul,sum_mul_sum,columnCoeff,columns]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms blend_bdd
#print axioms columns_bdd
#print axioms columns_budget
#print axioms columns_expand

end Cyclic.Orders.Joint.Crossing
end
