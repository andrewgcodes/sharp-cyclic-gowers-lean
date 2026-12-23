import OrdersControlQuantBounds
import OrdersDenomQuantPair

/-!
# Displacement bounds for a normalized binomial curve

A single axis in ordered coordinates is unchanged by the raw chart.
We therefore estimate only a single clock or jet step, using the
original model for displacement comparisons.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
open Tri.Quant (PairBound)
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} {C U t s : ℝ}

def degree (k : ℕ) := 1+(1+(k+1))*(k+1)

lemma degree_pos (k : ℕ) : 1 ≤ degree k := by unfold degree;omega

lemma step_eq (U : ℝ) (k : ℕ) : U * (U * U^(k+1))^(k+1) = U ^ degree k := by
  unfold degree
  rw [pow_add U 1,pow_mul,pow_add U 1,pow_one]

lemma displacement (hc : G.ChartBound U) (h₁ : 0 ≤ t) {x y z : Vec d}
    (hx : PairBound t U x y) (hz : PairBound t U z 0) :
    ‖G.mul (G.mul x z) (G.inv y)‖ ≤ U^degree G.step*t := by
  have hy : PairBound t U y y := ⟨hx.right,hx.right,by
    rw [sub_self,norm_zero];exact mul_nonneg (zero_le_one.trans hc.one) h₁⟩
  have h := hx.mul hz hc hc.one
  have g := hy.inv hc hc.one
  have hb := (h.mul g hc (one_le_mul_of_one_le_of_one_le hc.one (one_le_pow₀ hc.one))).diff
  rw [G.mul_zero,G.mul_inv,sub_zero,step_eq] at hb
  exact hb

lemma eval_bound (h : CurveBound G.step C) (a : Coeff G) (ha : a ∈ Set.Icc 0 1)
    (hs : ‖s‖ ≤ G.step+1) : ‖eval G a s‖ ≤ C := by
  have hc : 0 ≤ C := by linarith [h.two]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  have hn := (norm_le_pi_norm a i).trans (coeff_norm G ha)
  exact (h.bound (Nat.succ_le_succ (G.degree i)) _ hn _ hs).trans
    (mul_le_of_le_one_right hc hn)

lemma eval_diff (h : CurveBound G.step C) (a : Coeff G) (ha : a ∈ Set.Icc 0 1)
    (hs : ‖s‖ ≤ G.step+1) (ht : ‖t‖ ≤ G.step+1) :
    ‖eval G a s - eval G a t‖ ≤ C * ‖s-t‖ := by
  have hc : 0 ≤ C := by linarith [h.two]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact h.lip (Nat.succ_le_succ (G.degree i)) (a i)
    ((norm_le_pi_norm a i).trans (coeff_norm G ha)) _ _ hs ht

lemma tick_axis (G : Model d) (i : Fin (dim G)) (t : ℝ) :
    ‖tick G (axis i t)‖ ≤ |t| := by
  rw [tick,Raw.encode_axis,← norm_axis i t]
  exact clock_norm G _

lemma axis_shift (hk : 1 ≤ G.step) (h : CurveBound G.step C) (hc : C ≤ U)
    (hg : G.ChartBound U) (a : Coeff G) (ha : a ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) (i : Fin (dim G)) (ht : |t| ≤ 1) :
    ‖shift G a s (axis i t)‖ ≤ U^degree G.step * |t| := by
  have hC : 0 ≤ C := by linarith [h.two]
  have hs₁ : ‖s‖ ≤ 1 := (Real.norm_of_nonneg hs.1).le.trans hs.2
  have hs' : ‖s‖ ≤ G.step+1 := hs₁.trans (le_add_of_nonneg_left (by positivity))
  have ht' : ‖s + tick G (axis i t)‖ ≤ G.step+1 :=
    (norm_add_le _ _).trans (add_le_add (hs₁.trans (by exact_mod_cast hk))
      ((tick_axis G i t).trans ht))
  apply displacement hg (abs_nonneg t)
  · refine ⟨(eval_bound h a ha ht').trans hc,(eval_bound h a ha hs').trans hc,?_⟩
    have he := eval_diff h a ha ht' hs'
    rw [add_sub_cancel_left] at he
    exact he.trans (mul_le_mul hc (tick_axis G _ _) (norm_nonneg _) (hC.trans hc))
  have hi : ‖axis i t‖ ≤ 1 := by rwa [norm_axis]
  have hh := value_norm h (axis i t) hi hs'
  rw [norm_axis] at hh
  rw [atTime,Raw.encode_axis]
  exact ⟨hh.trans ((mul_le_of_le_one_right hC ht).trans hc),
    by rw [norm_zero]; exact hC.trans hc,by rw [sub_zero]; exact hh.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

lemma conjugate_bound (hc : G.ChartBound U) {a b : Vec d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖conjBy G a b‖ ≤ U^degree G.step * ‖b‖ := by
  exact displacement hc (norm_nonneg _) ((PairBound.same (norm_nonneg b) ha).mono
    hc.one (norm_nonneg _)) ((PairBound.zero_right hb).mono hc.one (norm_nonneg _))

#print axioms axis_shift
#print axioms conjugate_bound
end Cyclic.Orders.Nil.Period.Quant
