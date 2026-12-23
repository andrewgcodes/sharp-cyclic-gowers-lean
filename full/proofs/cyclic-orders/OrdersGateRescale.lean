import OrdersGateRaw

/-! Simultaneous bounded lifts of the transverse and long
components. Dividing by a scale independent of the domain
size makes all the tested words small. -/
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
namespace Frame
variable (P : Frame B r a)

def limit (a : ℕ) : ℝ := 16*(2:ℝ)^(3*a+1)

theorem rescale (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (hr : r ≤ 2^a) (R : Represents A F B u q a)
    (y : I → Vec d) (hy : y o = 0)
    (he : ∀ w, Tests A q w → eval y w = P.remainder (realZ (u w))) :
    ∃ v : I → Vec d, v o = 0 ∧ (∀ i, ‖v i‖ ≤ limit a) ∧
      ∀ w, Tests A n w → eval v w = P.remainder (realZ (u w)) := by
  have hu (j : Fin d) (w) (hw : Tests A q w) :
      |eval (fun i => y i j) w| ≤ (2:ℝ)^(3*a+1) := by
    rw [← eval_vector,he w hw,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (P.norm_remainder hr (R.size w hw))
  choose v hv hv' hval using fun j => Test.bounded_lift h ho hk hq hs
    (by positivity : 0 < (2:ℝ)^(3*a+1)) (fun i => y i j) (by rw [hy];rfl) (hu j)
  refine ⟨fun i j => v j i,funext hv,fun i => ?_,fun w hw => ?_⟩
  · unfold limit
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hv' j i).trans (mul_le_of_le_one_left (by positivity)
      (by simpa [eps] using (eps_le (show 0 ≤ s from Nat.zero_le s))))
  have hn : n ≤ q := by unfold horizon at hq;omega
  rw [← he w ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) hn),hw.2⟩]
  funext j
  rw [eval_vector,eval_vector]
  exact hval j w hw

#print axioms rescale
end Frame
end Cyclic.Orders.Joint.Gate
end
