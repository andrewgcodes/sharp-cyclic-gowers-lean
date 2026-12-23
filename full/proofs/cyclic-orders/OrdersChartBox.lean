import OrdersChartScale

/-! A displacement at the catalogue scale is in the graph and
is short enough for literal stability, after all allowed gaps. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}

lemma stride_cost (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hp : ∀ i, 0 < ‖b i‖) (i : Fin r) :
    (((B+1)*shifts K C b i:ℕ):ℝ)*‖col C (b i)‖ ≤
      ((K^2*K^2*stride (K^2) ‖b i‖:ℕ):ℝ)*‖col (K^2) (b i)‖ := by
  by_cases hs : ‖b i‖ ≤ radius C
  · rw [col,if_pos hs,col,if_pos (fine' hK hC (hp i) hs),shifts,side,if_pos hs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Nat.cast_le.mpr
    apply le_trans (Nat.mul_le_mul hB (Nat.mul_le_mul hr (Nat.mul_le_mul hr
      (Nat.mul_le_mul_right _ hr))))
    exact le_of_eq (by ring)
  rw [col,if_neg hs,norm_zero,mul_zero]
  positivity

theorem budget (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hp : ∀ i, 0 < ‖b i‖) (hn : 2^n ≤ K) :
    (∑ i, (((B+1)*shifts K C b i:ℕ):ℝ)*‖col C (b i)‖) ≤ eps n := by
  have h₀ : K ≤ K^2 := Nat.le_self_pow (by decide) _
  apply (sum_le_sum (s:=univ) fun i _ => stride_cost hK hC hr hB hp i).trans
  apply (ShortGrid.box_radius hp (hK.trans h₀) (le_trans (by omega) h₀)).trans
  unfold eps
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn.trans h₀)

theorem small (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hp : ∀ i, 0 < ‖b i‖) (hn : 2^n ≤ K)
    {x : Coeff r} (hx : Within (shifts K C b) x) {m : ℕ} (hm : m ≤ B+1) :
    ‖m • combine (fun i => col C (b i)) x‖ ≤ eps n := by
  rw [← map_nsmul]
  refine le_trans (ShortGrid.norm_combine ?_) (budget hK hC hr hB hp hn)
  intro i
  rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,Nat.abs_cast,Int.abs_eq_natAbs]
  exact_mod_cast Nat.mul_le_mul hm (hx i)

#print axioms small
end Cyclic.Orders.Joint.Chart
end
