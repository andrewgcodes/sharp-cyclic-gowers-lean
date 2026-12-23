import OrdersControlPeriod
import OrdersQuantDefs

/-!
# Fixed degree interpolation bounds

The only compactness here is in a single scalar curve of degree at
most k. Its constants can be chosen before the ambient dimension.
The raw product is estimated by forward differences at integer nodes.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d k n : ℕ} {G : Model d} {M C : ℝ}

structure CurveBound (k : ℕ) (C : ℝ) : Prop where
  two : 2 ≤ C
  bound : ∀ {n : ℕ}, n ≤ k+1 → ∀ a : Vec n, ‖a‖ ≤ 1 →
    ∀ t : ℝ, ‖t‖ ≤ k+1 → ‖curve a t‖ ≤ C * ‖a‖
  lip : ∀ {n : ℕ}, n ≤ k+1 → ∀ a : Vec n, ‖a‖ ≤ 1 →
    ∀ t u : ℝ, ‖t‖ ≤ k+1 → ‖u‖ ≤ k+1 → ‖curve a t - curve a u‖ ≤ C * ‖t-u‖

theorem curve_bound (k : ℕ) : ∃ C : ℝ, CurveBound k C := by
  have aux (n : ℕ) : ∃ c, LipschitzOnWith c (fun x : Vec n × ℝ => curve x.1 x.2)
      (Metric.closedBall 0 (k+1:ℝ)) :=
    smooth_curve.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  choose c hc using aux
  let C := (2:ℝ) + ∑ j ∈ range (k+2), (c j:ℝ)
  have h₁ : 2 ≤ C := le_add_of_nonneg_right (by positivity)
  have h₂ (j : ℕ) (hj : j ≤ k+1) : (c j:ℝ) ≤ C := by
    refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
    exact single_le_sum (f := fun i => (c i:ℝ)) (fun i _ => (c i).coe_nonneg)
      (mem_range.mpr (by omega))
  have hb {n : ℕ} {a : Vec n} (ha : ‖a‖ ≤ 1) {t : ℝ} (ht : ‖t‖ ≤ k+1) :
      (a,t) ∈ Metric.closedBall 0 (k+1:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (ha.trans (le_add_of_nonneg_left (by positivity))) ht
  refine ⟨C,h₁,?_,?_⟩
  · intro n hn a ha t ht
    have h := (hc n).dist_le_mul _ (hb ha ht) _ (hb (by simp : ‖(0:Vec n)‖ ≤ 1) ht)
    have hz : curve (0 : Vec n) t = 0 := by simp [curve]
    simp only [hz,dist_zero_right,Prod.dist_eq,dist_self,max_eq_left (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (h₂ _ hn) (norm_nonneg _))
  intro n hn a ha t u ht hu
  have h := (hc n).dist_le_mul _ (hb ha ht) _ (hb ha hu)
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h
  simp only [dist_eq_norm_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right (h₂ _ hn) (norm_nonneg _))

lemma term_norm (G : Model d) (x : Jet G) (i : Fin d) : ‖terms G x i‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm x _

lemma clock_norm (G : Model d) (x : Jet G) : ‖clock G x‖ ≤ ‖x‖ := norm_le_pi_norm x (key G none)

lemma value_norm (h : CurveBound G.step C) (x : Jet G) (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : ‖t‖ ≤ G.step+1) : ‖value G x t‖ ≤ C * ‖x‖ := by
  have hc : 0 ≤ C := by linarith [h.two]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (h.bound ((G.degree i).trans (Nat.le_succ _)) (terms G x i)
    ((term_norm _ _ _).trans hx) _ ht).trans
      (mul_le_mul_of_nonneg_left (term_norm G x i) hc)

lemma coeff_bound (n : ℕ) (f : ℝ → ℝ) (hf : ∀ i : ℕ, i ≤ n → ‖f i‖ ≤ M) :
    ‖coeff f n‖ ≤ 2^n*M := by
  induction n generalizing f M with
  | zero => simpa only [coeff,Nat.cast_zero,pow_zero,one_mul] using hf 0 le_rfl
  | succ n ih =>
    have h (i : ℕ) (hi : i ≤ n) : ‖delta f i‖ ≤ 2*M := by
      rw [delta,← Nat.cast_succ,two_mul]
      exact norm_sub_le_of_le (hf _ (by omega)) (hf _ (by omega))
    rw [coeff,pow_succ,mul_assoc]
    exact ih _ h

#print axioms curve_bound
#print axioms coeff_bound
end Cyclic.Orders.Nil.Period.Quant
