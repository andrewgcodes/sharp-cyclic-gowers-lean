import OrdersNetworkExactFourInitial

/-! A walk with the first leaf removed is a convolution with all
negative copies and all but one of the positive copies. Thus charging
that leaf uses at most the average of the positive increments. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] (μ : Law ω) (X : ω → G)

lemma append_last (V P : Law G) (m : ℕ) :
    ((V.conv (convPow P m)).cost P) * ((m:ℝ)+1) ≤
      (V.conv (convPow P (m+1))).H - V.H := by
  induction m with
  | zero => simp [Law.cost]
  | succ m ih =>
    have he := Law.diminish (V.conv (convPow P m)) P P
    rw [Law.conv_assoc,← convPow_succ] at he
    have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ (m:ℝ)+1 by positivity)
    have huv : (V.conv (convPow P (m+1))).cost P =
        (V.conv (convPow P (m+1+1))).H - (V.conv (convPow P (m+1))).H := by
      rw [Law.cost,Law.conv_assoc,← convPow_succ]
    rw [Nat.cast_succ,mul_add _ _ 1,mul_one]
    linarith only [ht,huv,ih]

lemma first_cost (hi : Function.Injective X) (k : ℕ) :
    (rest μ X (k+1)).cost (μ.map X) * 2^k ≤ (full μ X (k+1)).H - μ.H := by
  let q := 2^k-1
  let P := μ.map X
  let V := convPow P.opp (2^k)
  have hq : q+1=2^k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hp : μ.H ≤ V.H := by
    unfold V
    rw [← hq,add_comm q,convPow_add,convPow_one]
    exact (Law.H_map_inj μ X hi).symm.le.trans
      ((Law.H_opp P).symm.le.trans (sub_nonneg.mp (Law.cost_nonneg _ _)))
  have ht := append_last V P q
  rw [show (q:ℝ)+1 = (2:ℝ)^k by exact_mod_cast hq,hq] at ht
  rw [rest_power,pair_power,convPow_conv]
  exact ht.trans (sub_le_sub_left hp _)

lemma first_drop (hi : Function.Injective X) (k : ℕ) :
    ((powerLaw μ (k+1)).MI (first (k+1)) (walk X (k+1))) * 2^k ≤
      (full μ X (k+1)).H - μ.H := by
  have hmi : (powerLaw μ (k+1)).MI (first (k+1)) (walk X (k+1)) =
      (rest μ X (k+1)).cost (μ.map X) := by
    rw [Law.MI]
    have ht : (powerLaw μ (k+1)).ent (first (k+1)) = μ.H :=
      congrArg Law.H (first_law μ _)
    change _ + (full μ X (k+1)).H -
      (powerLaw μ (k+1)).ent (fun w => (first (k+1) w,walk X (k+1) w)) = _
    rw [ht,first_ent,full_rest,Law.cost]
    ring
  rw [hmi]
  exact first_cost μ X hi k

lemma cost_against (V P : Law G) (m : ℕ) :
    V.cost (convPow P m) ≤ (m:ℝ)*V.cost P := by
  induction m with
  | zero => simp [Law.cost]
  | succ m ih =>
    have h := Law.diminish V (convPow P m) P
    rw [convPow_succ,Nat.cast_succ,add_mul,one_mul]
    unfold Law.cost at *
    rw [← Law.conv_assoc]
    linarith

lemma walk_against (V : Law G) (hv : V.opp = V) (k : ℕ) :
    (full μ X (k+1)).H ≤ V.H + 2*2^k * V.cost (μ.map X) := by
  let P := μ.map X
  have h : V.cost (P.opp.conv P) ≤ 2 * V.cost P := by
    have ha := Law.diminish V P.opp P
    have hb := Law.cost_opp V P
    rw [hv] at hb
    unfold Law.cost at *
    rw [← Law.conv_assoc]
    linarith
  have hl := (cost_against V _ (2^k)).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  unfold P at hl
  rw [Nat.cast_pow,Nat.cast_ofNat,← pair_power μ X] at hl
  have hr := (full μ X (k+1)).cost_nonneg V
  rw [Law.cost,Law.conv_comm] at hr
  rw [Law.cost] at hl
  linarith

#print axioms first_drop
#print axioms walk_against
end Retain
end Cyclic.Orders.NearFour.Exact
end
