import OrdersReplicasBuild

/-! One enlargement suffices for all three private
rows and for the two shared lists. It need not be fixed before
the rank constant from the first comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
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

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


def scale (A B : ℕ) :=
  A + B + (Walks.factor₀ + Walks.factor₀ + Walks.factor₀) + Walks.side + 10

theorem second (A B : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 → e ≤ n → l ≤ n^2 →
    ∀ {I H : Type} [Fintype I] [AddCommGroup I] [Fintype H] [AddCommGroup H],
    Fintype.card H ≤ 2^(l+1) →
    ∀ {W : Fin d → ℝ} {f : I → H → ℝ} {F : Family n W e f}
    (D : Data n ((A+1)*n) W e f F (B*n^3)), Nonempty (Result D (A*n) C) := by
  obtain ⟨C,N,hC,h⟩ := family (scale A B) (by unfold scale;omega)
  refine ⟨C,N,hC,?_⟩
  intro n e d l hN hn hd he hl I H _ _ _ _ hH W f F D
  obtain ⟨p,P,hP⟩ := private_lists (by omega) he hl hH F
  apply build (A:=scale A B*n) D hP (by omega) (by rw [add_mul,one_mul];omega)
  · unfold scale
    simp only [add_mul]
    omega
  · unfold scale
    simp only [add_mul]
    omega
  apply h n hN hn
  · rw [← add_mul,← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold scale;omega)
  have hh : 1+B ≤ scale A B := by unfold scale;omega
  exact (Nat.add_le_add hd D.rank).trans
    ((show n^3+B*n^3=(1+B)*n^3 by ring).le.trans (Nat.mul_le_mul_right _ hh))

#print axioms second
end Cyclic.Orders.Joint.Replicas
end
