import SharpDenomSparseFactor
import Mathlib.Tactic.Linarith

/-! Integral wedge decompositions after the common dilation. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


theorem Data.E_symmetric (M : Data C t) (i : ι) (j k : κ) :
    M.E i j k = M.E i k j := congrArg (fun A : Matrix κ κ ℤ => A k j) (M.symm i)

theorem Data.wedge (M : Data C t) (i : ι) (j k : κ) :
    (M.q:ℚ)^2 * (C i j k - C i k j) =
      ∑ u, ((M.a i u j:ℚ) * M.b i u k - (M.a i u k:ℚ) * M.b i u j) := by
  have he := congrArg (fun z : ℤ => (z:ℚ)) (M.E_symmetric i j k)
  simp only [Data.E,Matrix.sub_apply,Int.cast_sub,M.D_eq,cross,Matrix.of_apply,
    Int.cast_sum,Int.cast_mul] at he
  rw [sum_sub_distrib,mul_sub]
  linarith only [he]

theorem alternating [Fintype ι] [Fintype κ] (B : ι → Matrix κ κ ℚ) (t : ι → ℕ)
    (halt : ∀ i, (B i)ᵀ = -B i) (hr : ∀ i, (B i).rank ≤ t i) :
    ∃ q : ℕ, 0 < q ∧ ∃ a b : ∀ i, Fin (t i) → κ → ℤ, ∀ i j k,
      (q:ℚ)^2 * B i j k = ∑ u, ((a i u j:ℚ) * b i u k - (a i u k:ℚ) * b i u j) := by
  let C := fun i => Matrix.of (fun j k => B i j k / 2)
  have he (i) : C i - (C i)ᵀ = B i := by
    ext j k
    have h : B i k j = -B i j k := congrArg (fun A : Matrix κ κ ℚ => A j k) (halt i)
    simp only [C,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,h]
    ring
  obtain ⟨M⟩ := sparse C t (fun i => (he i).symm ▸ hr i)
  refine ⟨M.q,M.q_pos,M.a,M.b,?_⟩
  intro i j k
  rw [← M.wedge]
  exact congrArg (fun A : Matrix κ κ ℚ => (M.q:ℚ)^2 * A j k) (he i).symm

#print axioms Data.wedge
#print axioms alternating
end Cyclic.Sharp.Sparse
end
