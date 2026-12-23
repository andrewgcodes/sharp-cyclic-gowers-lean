import OrdersSlideResidual

/-! Exact pointwise representation for an arbitrary finite
integer graph with the given growth and discrepancy bounds.
All readouts are congruent over that same graph. -/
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

variable {N R : ℕ}

def threshold (k N : ℕ) := Gate.cost₀ k (horizon N (2*N+4))

theorem rechart (h : Test.Sparse A z q J) (ho : A o = 0) (hf : F o = 0)
    (hk : J+2 ≤ 2^k) (hkn : k ≤ N) (hq : threshold k N ≤ q)
    (hN : 2 ≤ N) (ha : Gate.loss k ≤ 8*N) (hR : R ≤ 2^k)
    (hc : Gate.Covered A F (5*N+q) (N*R)) :
    ∃ (d D : ℕ), N*d ≤ N*R+J ∧ 1 ≤ D ∧ D ≤ 2^(2*N) ∧
      Listed A (fun i => D • F i) (24*N+6) d := by
  have h₀ := hR.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hkn)
  have h₁ : R+1 ≤ (2^N)^3 := by
    rw [← pow_mul]
    have hx : N+1 ≤ N*3 := by omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide) hx)
    have hp : 1 ≤ 2^N := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ];omega
  obtain ⟨d,hd,B,D,hD,hD',_,v,L,hv,he⟩ := Gate.rechart h ho hf hk
    (n:=horizon N (2*N+4)) hq hN ha hR h₁ hc
  let n := horizon N (2*N+4)
  have hn : n ≤ q := (Gate.before k n).trans ((Gate.before k _).trans
    ((Gate.before k _).trans hq))
  have hm : Gate.residual F D B v o = 0 := by simp [Gate.residual,hv,hf]
  obtain ⟨r,hr,hv'⟩ := simple (h.restrict hn) ho
    (hk.trans (Nat.pow_le_pow_right (by decide) hkn)) (s:=2*N+4) le_rfl le_rfl
    (by omega : 2 ≤ 24*N+6) hm (Gate.exact_residual he)
  refine ⟨d+r,D,?_,hD,?_,?_⟩
  · rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left N hd) hr
  · rwa [mul_comm 2 N,pow_mul]
  have H := (principal he).add hv'
  have hEq : (fun i => Gate.dot B (v i) + Gate.residual F D B v i) =
      (fun i => D • F i) := funext fun i => by rw [Gate.residual,add_comm,sub_add_cancel]
  rwa [hEq] at H

#print axioms rechart
end Cyclic.Orders.Joint.Slide
end
