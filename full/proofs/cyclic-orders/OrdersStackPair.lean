import OrdersStackChain

/-! Choose a single fixed set of eighteen rows and
prototypes for a dense set of inputs. The tag count and the
density threshold do not involve the tested word length. -/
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



open Ordered (Row)
open Coefficients (chain)

theorem pair (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 → e ≤ n → l ≤ n^2 →
    ∀ {W : Fin d → ℝ} {F : Row 2 (Spread.Cycle l) ℝ},
      chain (boxBalls e W) 2 n F →
      ∃ G : Family n W e (uncurryRow F), Nonempty (Data n (A*n) W e (uncurryRow F) G (C*n^3)) := by
  obtain ⟨C,N,hC,h⟩ := first A ha
  refine ⟨C,N,hC,?_⟩
  intro n e d l hN hn hd he hl W F hF
  have hH : Fintype.card (Spread.Cycle l) ≤ 2^(l+1) := by
    unfold Spread.Cycle
    rw [ZMod.card,pow_succ']
  obtain ⟨G⟩ := family hF
  exact ⟨G,h hN hn (hd.trans (Nat.le_mul_of_pos_left _ ha)) he hl hH G⟩

#print axioms pair
end Cyclic.Orders.Joint.Stack
end
