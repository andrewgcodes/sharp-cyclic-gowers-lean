import OrdersShortQuantMon
import OrdersPartnersBin
import OrdersPartnersCard
import Mathlib.Data.Nat.Choose.Bounds

/-! Stability of the triangular Newton interpolation system.
Each stage decreases the unweighted degree strictly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

lemma node_norm (a : Index G) : ‖node a‖ ≤ (G.step:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [node,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (coord_le G a.val i).trans a.property

lemma mon_node_bound (a b : Index G) : |mon b.val (node a)| ≤ (2:ℝ)^G.step := by
  rw [mon_node,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : ∏ i, (a.val i).choose (b.val i) ≤ (2:ℕ)^G.step := calc
    _ ≤ ∏ i, 2^(a.val i) := prod_le_prod' fun i _ => Nat.choose_le_two_pow _ _
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) (degree_sum a)
  exact_mod_cast h

private lemma row_estimate {A : ℝ} (hA : 2*((d:ℝ)+1) ≤ A) (a : Index G) :
    1 + ((predecessors a).card:ℝ)*2^G.step ≤ A^(G.step+1) := by
  have ha : 2 ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hc : ((predecessors a).card:ℝ) ≤ ((d:ℝ)+1)^G.step := by
    exact_mod_cast (card_le_univ (predecessors a)).trans (index_card G)
  have hp : ((predecessors a).card:ℝ)*2^G.step ≤ A^G.step := calc
    _ ≤ ((d:ℝ)+1)^G.step * 2^G.step := by gcongr
    _ ≤ A^G.step := by rw [← mul_pow,mul_comm]; gcongr
  rw [pow_succ]
  nlinarith only [hp,one_le_pow₀ (by linarith : 1 ≤ A) (n := G.step),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A^G.step)]

theorem Represents.stability {f g : Vec d → ℝ} {c c' : Index G → ℝ}
    (hf : Represents G f c) (hg : Represents G g c')
    {A E : ℝ} (hA : 2*((d:ℝ)+1) ≤ A) (hE : 0 ≤ E)
    (he : ∀ a : Index G, |f (node a) - g (node a)| ≤ E) (a : Index G) :
    |c a - c' a| ≤ A^((G.step+1)*(G.step+1)) * E := by
  let H := A^(G.step+1)
  have ha : 1 ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hh : 1 ≤ H := one_le_pow₀ ha
  suffices ∀ n : ℕ, ∀ a : Index G, (∑ i, a.val i) < n → |c a-c' a| ≤ H^n*E by
    rw [pow_mul]
    exact this _ a (Nat.lt_succ_of_le (degree_sum a))
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a h
    have hs : |∑ b ∈ predecessors a, (c b-c' b)*mon b.val (node a)| ≤
        ((predecessors a).card:ℝ)*(H^n*E*2^G.step) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (g := fun _ => H^n*E*2^G.step) ?_).trans (by simp)
      intro b hb
      have hl : (∑ i, b.val i) < ∑ i, a.val i := (mem_filter.mp hb).2
      rw [abs_mul]
      exact mul_le_mul (ih b (by omega)) (mon_node_bound a b) (abs_nonneg _) (by positivity)
    rw [hf.recover a,hg.recover a,sub_sub_sub_comm,← sum_sub_distrib]
    simp_rw [← sub_mul]
    have h₀ : E ≤ H^n*E := le_mul_of_one_le_left hE (one_le_pow₀ hh)
    apply (abs_sub _ _).trans
    apply (add_le_add ((he a).trans h₀) hs).trans
    calc
      _ = (1+((predecessors a).card:ℝ)*2^G.step)*(H^n*E) := by ring
      _ ≤ H * (H^n*E) := mul_le_mul_of_nonneg_right (row_estimate hA a) (by positivity)
      _ = _ := by rw [pow_succ',mul_assoc]

#print axioms Represents.stability
end Cyclic.Orders.Nil.Bin
end
