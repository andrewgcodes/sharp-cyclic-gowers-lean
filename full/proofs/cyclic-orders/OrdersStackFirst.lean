import OrdersStackData

/-! The original arithmetic allowance covers both the
premise values and the combined row error. The same test dimension
works for all sufficiently large scales. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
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



theorem first (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ A*n^3 → e ≤ n → l ≤ n^2 →
    ∀ {I H : Type} [Fintype I] [AddCommGroup I] [Fintype H] [AddCommGroup H],
    Fintype.card H ≤ 2^(l+1) → ∀ {W : Fin d → ℝ} {f : I → H → ℝ} (F : Family n W e f),
      Nonempty (Data n (A*n) W e f F (C*n^3)) := by
  obtain ⟨C,N,hC,h⟩ := Wide.private_rows (A+4) (by omega : 1 ≤ A+4)
  refine ⟨C,N,hC,?_⟩
  intro n e d l hN hn hd he hl I H _ _ _ _ hH W f F
  obtain ⟨g,j,r,U,hr,hU⟩ := h hN hn (hd.trans (Nat.mul_le_mul_right _ (by omega)))
    he hl hH W f F.regular
  let P := Success n ((A+4)*n) W U (fun i y => f i y - g i (j i y))
  obtain ⟨a,c,S,hS,hg⟩ := fixed F P hU
  have hk : A*n+1+(n+e)+1 ≤ (A+4)*n := by rw [add_mul];omega
  exact ⟨⟨a,c,S,joint F a j,r,U,hr,hS,fun x hx => (hg x hx).2,
    fun x hx => use_row F a x c (hg x hx).2 g j hk (hg x hx).1⟩⟩

#print axioms first
end Cyclic.Orders.Joint.Stack
end
