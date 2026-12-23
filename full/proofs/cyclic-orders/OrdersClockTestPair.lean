import OrdersClockTestThree

/-! All fixed tests share an integer measurement at
a cost chosen before the requested signed word length. This gives
both comparisons at the same measurement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



open Ordered (Row)
open Coefficients (chain)
open Stack (uncurryRow)

structure Pair (B C J A n e : ℕ) (W : Vec d) (F : Row 2 (ZMod m) ℝ) where
  family : Stack.Family n W e (uncurryRow F)
  data : Stack.Data n ((A+J+1)*n) W e (uncurryRow F) family (B*n^3)
  tests : Replicas.Result data ((A+J)*n) C
  readout : Witness data (J*n)

theorem pair :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ A : ℕ, ∃ B C N : ℕ, 1 ≤ B ∧ 1 ≤ C ∧
    ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 → e ≤ n → l ≤ n^2 →
    ∀ {W : Vec d} {F : Row 2 (Spread.Cycle l) ℝ},
    chain (boxBalls e W) 2 n F → Nonempty (Pair B C J A n e W F) := by
  obtain ⟨J,hJ,h⟩ := witness
  refine ⟨J,hJ,?_⟩
  intro A
  obtain ⟨B,C,N,hB,hC,h₀⟩ := Replicas.pair (A+J)
  refine ⟨B,C,N,hB,hC,?_⟩
  intro n e d l hN hn hd he hl W F hF
  obtain ⟨G,D,⟨T⟩⟩ := h₀ hN hn hd he hl hF
  have hm : 2*2^l ≤ (2:ℕ)^(n^2+1) :=
    (pow_succ' _ l).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd' : d ≤ 2^(48*n) := by
    apply hd.trans
    apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨M⟩ := h hn he hm hd' D
  exact ⟨⟨G,D,T,M⟩⟩

#print axioms pair
end Cyclic.Orders.Joint.Digits
end
