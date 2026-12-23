import OrdersPromoteFlagInverse
import OrdersPromoteFlagDecay
import OrdersFlagDefs

/-! The one-dimensional Fourier absolute sum is bounded by 16,
with the same bound times H^(-1/2) beyond side H. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m n : ℕ} [NeZero p]

theorem l1_sq {f : ZMod p → ℂ} (hb : Bdd f) (hf : ∀ x, ‖f (x+1) - f x‖ ≤ 16/(p:ℝ))
    (L : Finset (ZMod p)) (H : ℕ) (h : ∀ k ∈ L, H ≤ (label k).natAbs) :
    (∑ k ∈ L, ‖hat f k‖)^2 ≤ 136/((H:ℝ)+1) := by
  let u := fun k : ZMod p => invWeight (label k).natAbs
  let v := fun k => (((label k).natAbs:ℝ)+1) * ‖hat f k‖
  have he (k : ZMod p) : u k * v k = ‖hat f k‖ := by
    unfold u v invWeight
    rw [one_div,inv_mul_cancel_left₀ (by positivity)]
  have hv : ∑ k ∈ L, v k ^ 2 ≤ 34 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (weighted_energy hb hf)
  have hp := sum_mul_sq_le_sq_mul_sq L u v
  simp only [he] at hp
  apply hp.trans
  refine (mul_le_mul (inv_signed L label label_inj h) hv
    (sum_nonneg fun _ _ => sq_nonneg _) (by unfold invWeight;positivity)).trans_eq ?_
  unfold invWeight; ring

def large (n : ℕ) (k : ZMod p) := 2^(100*n) < (label k).natAbs

theorem scalar {a : ℝ} (p n : ℕ) [NeZero p] (c : ℝ) (ha : |a| ≤ 1) :
    ∃ w : ZMod p → ℂ, (∑ k, ‖w k‖) ≤ 16 ∧
      (∑ k, if large n k then ‖w k‖ else 0) ≤ 16*eps (50*n) ∧
      ∀ x, |center x-c| ≤ 1/16 → (∑ k, w k * chi k x) = e (a*center x) := by
  obtain ⟨f,hb,hf,hx⟩ := extend_patch p c ha
  refine ⟨hat f,?_,?_,fun x h => (inversion _ _).trans (hx x h)⟩
  · apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 16)
    exact (l1_sq hb hf univ 0 (fun _ _ => Nat.zero_le _)).trans (by norm_num)
  rw [← sum_filter]
  apply le_of_sq_le_sq _ (by unfold eps;positivity)
  refine (l1_sq hb hf _ (2^(100*n)) fun k hk => (show large n k from
    (mem_filter.mp hk).2).le).trans ?_
  rw [mul_pow,eps,div_pow,one_pow,← pow_mul,show 50*n*2=100*n by ring,
    ← mul_div_assoc,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right (show (136:ℝ) ≤ 16^2 by norm_num) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right zero_le_one))

#print axioms scalar
end Cyclic.Orders.Flag.Fraction
end
