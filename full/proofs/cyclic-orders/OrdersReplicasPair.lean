import OrdersReplicasWidth

/-! The second signed comparison on every two-variable
chain, with shared real generators. The common list is allowed to
depend on the total, and the three tags are unary. -/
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


open Ordered (Row)
open Coefficients (chain)
open Stack (uncurryRow)

theorem pair (A : ℕ) :
    ∃ B C N : ℕ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 →
    e ≤ n → l ≤ n^2 → ∀ {W : Fin d → ℝ} {F : Row 2 (Spread.Cycle l) ℝ},
    chain (boxBalls e W) 2 n F →
      ∃ G : Family n W e (uncurryRow F),
      ∃ D : Data n ((A+1)*n) W e (uncurryRow F) G (B*n^3),
        Nonempty (Result D (A*n) C) := by
  obtain ⟨B,N,hB,h⟩ := Stack.pair (A+1) (by omega)
  obtain ⟨C,M,hC,h₂⟩ := second A B
  refine ⟨B,C,max N M,hB,hC,?_⟩
  intro n e d l hN hn hd he hl W F hF
  have hH : Fintype.card (Spread.Cycle l) ≤ 2^(l+1) := by
    unfold Spread.Cycle
    rw [ZMod.card,pow_succ']
  obtain ⟨G,⟨D⟩⟩ := h (le_of_max_le_left hN) hn hd he hl hF
  exact ⟨G,D,h₂ (le_of_max_le_right hN) hn hd he hl hH D⟩

#print axioms pair
end Cyclic.Orders.Joint.Replicas
end
