import OrdersControlExactFourOrbit
import OrdersApexNearFourMetric

/-! A small displacement controls a whole base column, even if the top
phase coefficient is arbitrarily large. The last column of every valid
matrix is the corresponding identity column. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

namespace Action
variable {S : Shape r Y} {f : Op r Y} (h : Action S f)

variable [Fintype Y] [DecidableEq Y]

variable {u v : Vec r} {R ε : ℝ}

lemma low_bound (hR : 1 ≤ R) (hu : ‖u‖ ≤ R) (i : Row r Y) (hi : i ≠ last) :
    |h.mat u i base| ≤ R^2 := by
  have hb (j) := (Coord.abs_coord_le u j).trans hu
  cases i with
  | base => rw [h.base_entry,abs_one]; exact one_le_pow₀ hR
  | x j => rw [h.letter_entry];exact (hb j).trans (le_self_pow₀ hR (by decide))
  | slot2 j =>
    rw [h.pair_entry,abs_mul,sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) (zero_le_one.trans hR)
  | last => contradiction

lemma project_error {A : Matrix (Row r Y) (Row r Y) ℝ}
    (hR : 1 ≤ R) (hcard : (Fintype.card (Row r Y):ℝ) ≤ R) (hu : ‖u‖ ≤ R)
    (ha : S.pat.Valid 1 (fun _ => A)) (he : 0 ≤ ε)
    (hs : ∀ i j, |A i j - (if i=j then 1 else 0)| ≤ ε)
    (i : Row r Y) : |(A * h.mat u) i base - h.mat u i base| ≤ R^3*ε := by
  have hb (j : Row r Y) : |(A-1) i j * h.mat u j base| ≤ ε*R^2 := by
    rw [abs_mul,Matrix.sub_apply,Matrix.one_apply]
    by_cases hj : j = last
    · subst j
      have ho : ¬ S.pat.edge i last := by cases i <;> simp [Shape.pat,Shape.edge]
      rw [show A i last = _ from ha.off 0 i last ho,sub_self,abs_zero,zero_mul]
      positivity
    exact mul_le_mul (hs _ _) (h.low_bound hR hu j hj) (abs_nonneg _) he
  have hev : (A*h.mat u) i base - h.mat u i base = ((A-1) * h.mat u) i base := by
    rw [sub_mul,one_mul,Matrix.sub_apply]
  rw [hev,Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ε*R^2)).trans_eq (by ring)

lemma aligned_column {A Λ : Matrix (Row r Y) (Row r Y) ℝ}
    (hR : 1 ≤ R) (hcard : (Fintype.card (Row r Y):ℝ) ≤ R) (hu : ‖u‖ ≤ R)
    (ha : S.pat.Valid 1 (fun _ => A)) (he : 0 ≤ ε)
    (hs : ∀ i j, |A i j - (if i=j then 1 else 0)| ≤ ε)
    (hΛ : S.pat.Valid 1 (fun _ => Λ)) (hi : ∀ i j, ∃ z : ℤ, Λ i j = (z:ℝ))
    (heq : A * h.mat u = h.mat v * Λ) :
    ∃ c : Col r Y, c base = 1 ∧ (∀ i, Z (c i)) ∧
       ∀ i, |act S f v c i - h.mat u i base| ≤ R^3*ε := by
  let c := fun j => Λ j base
  have hz : c base = 1 := (hΛ.off 0 base base (by intro h';exact S.pat.ne h' rfl)).trans
    (if_pos rfl)
  refine ⟨c,hz,fun j => hi j base,fun i => ?_⟩
  have hc := h.project_error hR hcard hu ha he hs i
  rw [heq] at hc
  rw [← h.eval]
  exact hc

#print axioms aligned_column
end Action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
