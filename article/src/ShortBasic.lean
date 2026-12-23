import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform integer heights for a rectangular system with boundedly many columns.
The number of rows need not be bounded or even finite. -/

namespace Cyclic.Short

open Matrix Module

variable {d k B n : ℕ}

/-- A common bound for the determinant and every entry of the adjugate. -/
def height (d B : ℕ) : ℕ := d.factorial * (B+1)^d

/-- Allows one evaluation on a bounded vector and addition of a diagonal term. -/
def bound (d B : ℕ) : ℕ := (1+d*B)*height d B

theorem height_mono (hk : k ≤ d) : height k B ≤ height d B :=
  Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right (by omega) hk)

theorem height_le_bound : height d B ≤ bound d B :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem bound_le (hn : 2 ≤ n) (hd : d ≤ n) (hB : B ≤ 2^n) :
    bound d B ≤ 2^(n^5) := by
  have hd' : d + 1 ≤ 2^n := by have := Nat.lt_two_pow_self (n := n); omega
  have hB' : B + 1 ≤ 2^(n+1) := by rw [pow_succ]; omega
  have hp : n + (n+1) + (n*n + (n+1)*n) ≤ n^5 := by
    calc
      _ ≤ 4 * n^2 := by nlinarith
      _ ≤ n^2 * n^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    bound d B ≤ (2^n * 2^(n+1)) * ((2^n)^n * (2^(n+1))^n) := by
      refine Nat.mul_le_mul (le_trans ?_ (Nat.mul_le_mul hd' hB')) (Nat.mul_le_mul ?_ ?_)
      · nlinarith
      · exact (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left (show d ≤ 2^n by omega) d).trans
          (Nat.pow_le_pow_right (by positivity) hd))
      · exact (Nat.pow_le_pow_left hB' d).trans (Nat.pow_le_pow_right (by positivity) hd)
    _ = 2^(n + (n+1) + (n*n + (n+1)*n)) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hp

theorem sum_bound (f : Fin k → ℤ) (hf : ∀ i, (f i).natAbs ≤ B) :
    (∑ i, f i).natAbs ≤ k * B := by
  refine (Int.natAbs_sum_le _ f).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)

theorem det_bound (M : Matrix (Fin k) (Fin k) ℤ) (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ k.factorial * B^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.det_succ_row_zero, Nat.factorial_succ, pow_succ,
      show (k + 1) * k.factorial * (B ^ k * B) = (k+1) * (B * (k.factorial * B^k)) by ring]
    apply sum_bound
    intro j
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    exact Nat.mul_le_mul (hM 0 j) (ih _ (fun i l => hM _ _))

theorem adjugate_bound (M : Matrix (Fin k) (Fin k) ℤ) (hM : ∀ i j, (M i j).natAbs ≤ B)
    (i j : Fin k) : (M.adjugate i j).natAbs ≤ height k B := by
  rw [Matrix.adjugate_apply]
  apply det_bound
  intro a b
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs <;> have := hM a b <;> omega

variable {ι : Type}

/-- A subfamily indexed by the exact rank, from the given family itself. -/
theorem select_basis (v : ι → Fin d → ℚ) :
    ∃ a : Fin (finrank ℚ (Submodule.span ℚ (Set.range v))) ↪ ι,
      Submodule.span ℚ (Set.range (v ∘ a)) = Submodule.span ℚ (Set.range v) ∧
      LinearIndependent ℚ (v ∘ a) := by
  obtain ⟨κ, f, hfi, hs, hl⟩ := exists_linearIndependent' ℚ v
  let := hl.finite
  let := Fintype.ofFinite κ
  let e := (Fintype.equivFinOfCardEq (α := κ) (by
    rw [← hs, finrank_span_eq_card hl] :
    Fintype.card κ = finrank ℚ (Submodule.span ℚ (Set.range v)))).symm
  refine ⟨⟨f ∘ e, hfi.comp e.injective⟩, ?_, hl.comp e e.injective⟩
  change Submodule.span ℚ (Set.range ((v ∘ f) ∘ e)) = _
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hs]

/-- Rational coordinate vector of an integral row. -/
def rat (x : Fin d → ℤ) : Fin d → ℚ := fun j => x j

/-- One common nonsingular minor and a basis of the rational row span. -/
structure Pivot (A : ι → Fin d → ℤ) (B : ℕ) where
  entries : ∀ i j, (A i j).natAbs ≤ B
  k : ℕ
  le : k ≤ d
  row : Fin k ↪ ι
  col : Fin k ↪ Fin d
  basis : LinearIndependent ℚ (fun i => rat (A (row i)))
  span : Submodule.span ℚ (Set.range (fun i => rat (A (row i)))) =
    Submodule.span ℚ (Set.range (fun i => rat (A i)))
  det_ne : (Matrix.of (fun i j => A (row i) (col j))).det ≠ 0

theorem exists_pivot (A : ι → Fin d → ℤ) (hA : ∀ i j, (A i j).natAbs ≤ B) :
    Nonempty (Pivot A B) := by
  let v := fun i => rat (A i)
  let k := finrank ℚ (Submodule.span ℚ (Set.range v))
  obtain ⟨r, hs, hl⟩ := select_basis v
  let M : Matrix (Fin k) (Fin d) ℚ := Matrix.of (fun i => v (r i))
  have hr : M.rank = k := by rw [LinearIndependent.rank_matrix (M := M) hl, Fintype.card_fin]
  have hd : k ≤ d := by simpa only [hr, Fintype.card_fin] using M.rank_le_card_width
  rw [Matrix.rank_eq_finrank_span_cols] at hr
  have hc := select_basis M.col
  rw [hr] at hc
  obtain ⟨c, _, hli⟩ := hc
  refine ⟨⟨hA, k, hd, r, c, hl, hs, ?_⟩⟩
  intro hz
  let N := Matrix.of (fun i j => A (r i) (c j))
  have hN : IsUnit (N.map (fun x => (x : ℚ))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)
  rw [← Int.cast_det, show N.det = 0 from hz, Int.cast_zero] at hN
  exact hN.ne_zero rfl

#print axioms bound_le
#print axioms det_bound
#print axioms adjugate_bound
#print axioms exists_pivot

end Cyclic.Short
