import OrdersSlideCount
import Mathlib.NumberTheory.Bertrand

/-! Only an initial segment is needed. Bertrand's theorem
supplies a prime on the same scale as the digit budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {r : ℕ}

theorem small_rank (h : Test.Sparse A z q J) (hk : J+2 ≤ 2^k)
    (hs : 2*k+4 ≤ s) (hq : 2*k+2 ≤ q)
    (v : Fin r → I → ℝ) (hv : ∀ j, v j ∈ Small A s) (hi : LinearIndependent ℝ v) :
    k*r ≤ J := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k) (by positivity)
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let t := min r (J+1)
  let e := Fin.castLEEmb (min_le_left r (J+1))
  have hc : (t+1)*p+(t+1)*p ≤ 2^(2*k+2) := by
    have hh := Nat.mul_le_mul (show t+1 ≤ 2^k by unfold t;omega) hu
    rw [pow_add _ (2*k),mul_comm 2 k,pow_mul]
    linarith only [hh]
  have ht := count h (v ∘ e) (fun i => hv (e i)) (hi.comp e e.injective) hc hs hq
  have hb : k*t ≤ J := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hl.le t).trans ht
  have hk' : 1 ≤ k := by
    by_contra! hh
    rw [show k=0 by omega,pow_zero] at hk
    omega
  have ht' := (Nat.le_mul_of_pos_left t hk').trans hb
  rwa [show t = r by unfold t at ht' ⊢;omega] at hb

#print axioms small_rank
end Cyclic.Orders.Joint.Slide
end
