import OrdersGateAttained

/-! Choose actual columns and one simultaneous multiplier
using the finite growth bound. Coordinates are still measured
modulo the original integral kernel. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}
open NearFour.Exact (sums sums_iff)
variable {T : Finset G} {R N : ℕ}

theorem generate (h : Covered A F (5*N+q) (N*R)) (hN : 2 ≤ N)
    (hR : R+1 ≤ (2^N)^3) :
    ∃ d ≤ R, ∃ (B : Fin d → G) (D : ℕ), 1 ≤ D ∧ D ≤ (2^N)^2 ∧
      (∀ i, B i ∈ sums (2^N) (attained A F q)) ∧
      ∃ u, Represents A (fun i => D • F i) B u q (8*N) := by
  obtain ⟨T,ht,hc⟩ := h.control
  have hh : 4 ≤ 2^N := (show 4 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hN)
  obtain ⟨d,hd,B,D,hD,hD',hb,hr⟩ := Short.generators hh zero_attained hR T ht hc
  choose! u hu he using hr
  refine ⟨d,hd,B,D,hD,hD',hb,fun w => u (eval F w),?_,?_⟩
  · intro w hw
    have he' := he _ (show eval F w ∈ attained A F q from ⟨w,hw,rfl⟩)
    rw [← he',eval,eval,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  intro w hw
  have hv := realZ_bound (hu _ (show eval F w ∈ attained A F q from ⟨w,hw,rfl⟩))
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hv
  rw [mul_comm 8,pow_mul]
  exact hv

#print axioms generate
end Cyclic.Orders.Joint.Gate
end
