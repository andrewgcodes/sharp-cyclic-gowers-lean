import SharpCoordSparseCoords
import Mathlib.Tactic.Linarith

/-! Cost of the sparse shift coordinates, with a separate allowance
for a distinguished form whose rank can reach the passive dimension. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


open Sparse.Shift (dim dim_eq)

theorem rank_to_dimension [Fintype ι] [Fintype κ] (C : ι → Matrix κ κ ℚ) (r : ℕ)
    {n a : ℕ} (hn : 1 ≤ n) (hr : r ≤ a*n) (hk : Fintype.card κ ≤ a*n^2)
    (hi : Fintype.card ι ≤ a*n) (h : ∑ i, (C i - (C i)ᵀ).rank ≤ a*n^2) :
    dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ (6*a+2*a^2)*n^2 := by
  rw [dim_eq]
  have h₁ := Nat.mul_le_mul_left a (show n ≤ n^2 by simpa [sq] using Nat.mul_le_mul_left n hn)
  have h₂ := Nat.mul_le_mul hi (Nat.add_le_add_left hr 1)
  have h₃ := (Nat.div_le_self (r*(r+1)) 2).trans (Nat.mul_le_mul hr (Nat.add_le_add_right hr 1))
  nlinarith only [h₁,h₂,h₃,hr,hk,h]

theorem option_rank_sum [Fintype ι] [Fintype κ] (C : Option ι → Matrix κ κ ℚ)
    (h : ∑ i : ι, (C (some i) - (C (some i))ᵀ).rank ≤ N) :
    ∑ i, (C i - (C i)ᵀ).rank ≤ Fintype.card κ + N := by
  rw [Fintype.sum_option]
  exact Nat.add_le_add (Matrix.rank_le_card_width _) h

/-- Enough to bound the individual non-top ranks. -/
theorem option_dimension [Fintype ι] [Fintype κ] (C : Option ι → Matrix κ κ ℚ)
    (r : ℕ) (hn : 1 ≤ n) (hr : r ≤ a*n) (hk : Fintype.card κ ≤ a*n^2)
    (hi : Fintype.card ι ≤ a*n)
    (h : ∀ i, (C (some i) - (C (some i))ᵀ).rank ≤ a*n) :
    let A := a + a^2 + 1
    dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ (6*A+2*A^2)*n^2 := by
  intro A
  have ha : a ≤ A := by unfold A; omega
  apply rank_to_dimension C r hn (hr.trans (Nat.mul_le_mul_right _ ha))
    (hk.trans (Nat.mul_le_mul_right _ ha))
  · rw [Fintype.card_option]
    exact (Nat.add_le_add hi hn).trans ((show a*n+n = (a+1)*n by ring).le.trans
      (Nat.mul_le_mul_right n (show a+1 ≤ A by unfold A; omega)))
  · have hs : ∑ i : ι, (C (some i) - (C (some i))ᵀ).rank ≤ a^2*n^2 := by
      apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
      rw [sum_const,card_univ,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hi).trans_eq (by ring)
    apply (option_rank_sum C hs).trans
    unfold A
    nlinarith only [hk, Nat.zero_le (n^2)]

#print axioms rank_to_dimension
#print axioms option_dimension
end Cyclic.Sharp.Nil
end
