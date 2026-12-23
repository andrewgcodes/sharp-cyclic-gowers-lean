import OrdersRadixTestedCompare
import OrdersDropNearFourDualMotion
import OrdersTestTurns

/-! A small initial difference and a uniformly small chord
at every scale keep the next difference within a quarter turn.
Only the exact underlying turns are multiplied by the radix. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {x y K S δ ε : ℝ} {m : ℕ}


lemma phase_distance (h : |x-y| ≤ 1/4) : |x-y| ≤ ‖e x-e y‖ := by
  have hd := NearFour.Metric.Dual.phase_dist (h.trans_lt (by norm_num : (1:ℝ)/4 < 1/2))
  rw [← Test.Signal.phase_eq,← Test.Signal.phase_eq] at hd
  exact hd

theorem unroll (hK : 0 ≤ K) (hs : K*δ ≤ 1/4) (hx : |x-y| ≤ 1/4)
    (he : ∀ i ≤ m, ‖e (K^i*x) - e (K^i*y)‖ ≤ δ) :
    |K^m*x - K^m*y| ≤ δ := by
  induction m with
  | zero =>
    have hh := he 0 le_rfl
    simp only [pow_zero,one_mul] at hh ⊢
    exact (phase_distance hx).trans hh
  | succ m ih =>
    have hh := ih (fun i hi => he i (by omega))
    apply le_trans _ (he _ le_rfl)
    apply phase_distance
    rw [pow_succ',mul_assoc K (K^m) x,mul_assoc K (K^m) y,← mul_sub,abs_mul,abs_of_nonneg hK]
    exact (mul_le_mul_of_nonneg_left hh hK).trans hs

theorem recover_scale (hK : 0 ≤ K) (hs : K*δ ≤ 1/4) (hS : 0 < S)
    (hm : S ≤ K^m) (hx : |x| ≤ S/8) (hy : |y| ≤ S/8)
    (he : ∀ i ≤ m, ‖e (K^i*(x/S)) - e (K^i*(y/S))‖ ≤ δ) :
    |x-y| ≤ δ := by
  have hxy : |x/S - y/S| ≤ 1/4 := by
    rw [← sub_div,abs_div,abs_of_pos hS,div_le_iff₀ hS,sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hx,hy]
  have hb := unroll hK hs hxy he
  rw [← mul_sub,← sub_div,abs_mul,abs_of_nonneg (pow_nonneg hK m)] at hb
  have hu := (mul_le_mul_of_nonneg_right hm (abs_nonneg ((x-y)/S))).trans hb
  rwa [abs_div,abs_of_pos hS,← mul_div_assoc,mul_div_cancel_left₀ _ hS.ne'] at hu

#print axioms phase_distance
#print axioms unroll
#print axioms recover_scale

end Cyclic.Orders.Joint.Radix
end
