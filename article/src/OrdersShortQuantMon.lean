import OrdersBinDefs

/-! Uniform bounds for weighted binomial monomials. The denominator of
each Newton factor offsets the size of its translation. Thus the
exponent only counts degrees, even when there are many variables. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
set_option autoImplicit false
variable {d : ℕ} {R : ℝ}

private lemma factor_bound (hR : 1 ≤ R) {x : ℝ} (hx : |x| ≤ R) (n : ℕ) :
    |(x - n) / ((n:ℝ)+1)| ≤ R := by
  rw [abs_div,abs_of_pos (show 0 < (n:ℝ)+1 by positivity),div_le_iff₀ (by positivity)]
  have h : (n:ℝ) ≤ R*n := le_mul_of_one_le_left (by positivity) hR
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)];linarith)

private lemma bin_bound (hR : 1 ≤ R) {x : ℝ} (hx : |x| ≤ R) (n : ℕ) :
    |Period.bin n x| ≤ (2*R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Period.bin_succ,mul_div_assoc,abs_mul,pow_succ]
    exact mul_le_mul ih ((factor_bound hR hx n).trans (by linarith)) (abs_nonneg _) (by positivity)

private lemma bin_lip (hR : 1 ≤ R) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (n : ℕ) :
    |Period.bin n x - Period.bin n y| ≤ (2*R)^n * |x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t : ℝ → ℝ := fun z => (z-n)/((n:ℝ)+1)
    have ht : |t x - t y| ≤ |x-y| := by
      dsimp [t]
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      exact div_le_self (abs_nonneg _) (by simp)
    have he : Period.bin (n+1) x - Period.bin (n+1) y =
        (Period.bin n x - Period.bin n y) * t x + Period.bin n y * (t x - t y) := by
      rw [Period.bin_succ,Period.bin_succ,mul_div_assoc,mul_div_assoc _ (y-n)]
      change _ * t x - _ * t y = _
      ring
    rw [he,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul ih (factor_bound hR hx n) (abs_nonneg _) (by positivity))
      (mul_le_mul (bin_bound hR hy n) ht (abs_nonneg _) (by positivity))).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (2*R)^n * |x-y| by positivity)]

lemma degree_sum {G : Model d} (a : Index G) : ∑ i, a.val i ≤ G.step :=
  (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left (a.val i) (G.positive i))).trans a.property

private lemma partial_bound (hR : 1 ≤ R) {x : Vec d} (hx : ‖x‖ ≤ R)
    (a : Fin d → ℕ) (s : Finset (Fin d)) :
    |∏ i ∈ s, Period.bin (a i) (x i)| ≤ (2*R)^(∑ i ∈ s, a i) := by
  rw [abs_prod, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
    bin_bound hR ((norm_le_pi_norm x i).trans hx) _

private lemma partial_lip (hR : 1 ≤ R) {x y : Vec d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (a : Fin d → ℕ) (s : Finset (Fin d)) :
    |(∏ i ∈ s, Period.bin (a i) (x i)) - ∏ i ∈ s, Period.bin (a i) (y i)| ≤
      s.card * (2*R)^(∑ i ∈ s, a i) * ‖x-y‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,pow_add]
    have hi' := (bin_lip hR ((norm_le_pi_norm x i).trans hx)
      ((norm_le_pi_norm y i).trans hy) (a i)).trans
        (mul_le_mul_of_nonneg_left (show |x i-y i| ≤ ‖x-y‖ from norm_le_pi_norm (x-y) i)
          (by positivity))
    rw [show ∀ a b c d : ℝ, a*b - c*d = (a-c)*b + c*(b-d) from by intros;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hi' (partial_bound hR hx a s) (abs_nonneg _) (by positivity))
      (mul_le_mul (bin_bound hR ((norm_le_pi_norm y i).trans hy) (a i)) ih
        (abs_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)

theorem mon_estimate (G : Model d) (hR : 1 ≤ R) {x y : Vec d} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) (a : Index G) :
    |mon a.val x| ≤ (2*R)^G.step ∧
    |mon a.val x - mon a.val y| ≤ d * (2*R)^G.step * ‖x-y‖ := by
  have hpow := pow_le_pow_right₀ (show 1 ≤ 2*R by linarith) (degree_sum a)
  refine ⟨(partial_bound hR hx a.val univ).trans hpow,
    (partial_lip hR hx hy a.val univ).trans ?_⟩
  rw [card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)

private lemma base_bounds (d : ℕ) (hR : 1 ≤ R) :
    2*R ≤ 2*((d:ℝ)+1)*R ∧ d ≤ 2*((d:ℝ)+1)*R := by
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem mon_lip (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ∀ a : Index G, |mon a.val x - mon a.val y| ≤ (2*((d:ℝ)+1)*R)^C * ‖x-y‖ := by
  refine ⟨k+1,by omega,?_⟩
  intro d G hk R hR x y hx hy a
  apply (mon_estimate G hR hx hy a).2.trans
  rw [hk,pow_succ',mul_assoc,mul_assoc]
  obtain ⟨hp,hd⟩ := base_bounds d hR
  gcongr

theorem mon_bound (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ R : ℝ, 1 ≤ R → ∀ x : Vec d, ‖x‖ ≤ R →
      ∀ a : Index G, |mon a.val x| ≤ (2*((d:ℝ)+1)*R)^C := by
  refine ⟨k+1,by omega,?_⟩
  intro d G hk R hR x hx a
  apply (mon_estimate G hR hx hx a).1.trans
  have hp := (base_bounds d hR).1
  rw [hk]
  exact (pow_le_pow_right₀ (show 1 ≤ 2*R by linarith) (Nat.le_succ k)).trans
    (pow_le_pow_left₀ (by positivity) hp _)

#print axioms mon_bound
#print axioms mon_lip
end Cyclic.Orders.Nil.Bin
end
