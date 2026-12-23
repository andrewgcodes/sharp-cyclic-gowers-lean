import OrdersDropExactFourIterate

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Fresh
open Law

variable {p a C n d m j : ℕ} [NeZero p]
  {A : Finset (Plane p)} {P : Fin d → ZMod p} {X Y Z : Law (Plane p)}


lemma lower (h : Noise a C n d A P Z) (hX : U3Network.On A X) (Y : Law (Plane p)) :
    X.H + (Z.dif Z).H ≤ ((X.dif Y).conv (Z.dif Z)).H := by
  rw [← h.sep X hX,show X.dif Y = X.conv Y.opp from rfl,conv_assoc X,conv_comm Y.opp,←conv_assoc]
  exact sub_nonneg.mp (Law.cost_nonneg _ _)

lemma Opt.start (h : Opt A Z X Y) (hz : Noise a C n d A P Z) (ha : A.Nonempty) :
    Real.log (len A)-X.H ≤ 1000 * ↑(C*n) ∧ (X.conv Z).rd (Y.conv Z) ≤ ↑(C*n)+(d:ℝ) := by
  let U := uniform A ha
  have hu : U3Network.On A U := uniform_on ha
  have hs := h.2.2 U U hu hu
  have hh := hz.sub U U hu hu
  have hd := Z.diminish (U.dif U) Z.opp
  rw [Law.cost,Law.cost,conv_comm Z (U.dif U),conv_assoc] at hd
  change ((U.dif U).conv (Z.dif Z)).H - ((U.dif U).conv Z).H ≤ (Z.dif Z).H-Z.H at hd
  have hx := lower hz h.1 Y
  have hy := lower hz h.2.1 X
  rw [show Y.dif X = (X.dif Y).opp from (opp_dif _ _).symm,
    ← show ((X.dif Y).conv (Z.dif Z)).opp = (X.dif Y).opp.conv (Z.dif Z)
      by rw [opp_conv,opp_dif Z Z],H_opp] at hy
  have hg := hz.grow 1 le_rfl
  rw [copies_one,Nat.cast_one,mul_one] at hg
  have h₀ := mul_le_mul_of_nonneg_left log_bounds.2 (Nat.cast_nonneg (α:=ℝ) d)
  have he : U.H = Real.log (len A) := uniform_H ha
  simp only [score,he] at hs
  have hj := h.1.bound
  have hk := h.2.1.bound
  constructor
  · linarith only [hs,hh,hd,hx,hy,hj,hk]
  · rw [Law.rd,dif_cross,hz.graph X h.1,hz.graph Y h.2.1]
    linarith only [hs,hh,hd,hj,hk,hg,h₀]

lemma log_dyadic (h1 : 1 ≤ m) (h2 : m ≤ 2^j+1) : Real.log (2*(m:ℝ)) ≤ j+2 := by
  have hu : 2*m ≤ 2^(j+2) := by rw [pow_add]; have := Nat.one_le_two_pow (n:=j); omega
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := Real.log_le_log (show 0 < 2*(m:ℝ) by positivity)
    (show 2*(m:ℝ) ≤ 2^(j+2) by exact_mod_cast hu)
  rw [Real.log_pow] at he
  push_cast at he
  exact he.trans (mul_le_of_le_one_right (by positivity) log_bounds.2)

lemma Opt.dyadic_step (h : Opt A Z X Y) (hz : Noise a C n d A P Z) (ha : A.Nonempty) (j : ℕ) :
    change (X.conv Z) (Y.conv Z) (2^(j+1)) ≤
      126/125 * change (X.conv Z) (Y.conv Z) (2^j) +
        48 * (↑(C*n)+(d:ℝ)) * (j+1) := by
  let m := 2^j
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have h1 := (hz.grow _ hm).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (log_dyadic (j:=j) hm (Nat.le_succ _)) (Nat.cast_nonneg _)))
  have h2 := (hz.grow (m+1) (by omega)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (log_dyadic (j:=j) (by omega) (le_refl (m+1))) (Nat.cast_nonneg _)))
  have ht := h.telescoping hm
  have hs := (h.start hz ha).2
  have hd := doubling (X.conv Z) (Y.conv Z) m
  rw [pow_succ']
  simp only [Law.rd,deviation,change,sumH,copies_one] at ht hs hd ⊢
  have h3 : 0 ≤ ↑(C*n:ℕ)*(j:ℝ) := by positivity
  dsimp only [m] at *
  linarith only [h1,h2,ht,hs,hd,h3,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) (C*n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) j)]

lemma Opt.dyadic (h : Opt A Z X Y) (hz : Noise a C n d A P Z) (ha : A.Nonempty) (j : ℕ) :
    change (X.conv Z) (Y.conv Z) (2^j) +
      6000 * (↑(C*n)+(d:ℝ)) * (j+126) ≤ (126/125)^j * (756000 * (↑(C*n)+(d:ℝ))) := by
  induction j with
  | zero => simp only [change,pow_zero,sub_self,Nat.cast_zero]; exact le_of_eq (by ring)
  | succ j ih =>
    have hu := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 126/125)
    rw [pow_succ' (126/125:ℝ),Nat.cast_succ]
    linarith only [hu,h.dyadic_step hz ha j]

lemma Opt.upper (h : Opt A Z X Y) (hz : Noise a C n d A P Z) (ha : A.Nonempty)
    (hm : 1 ≤ m) (hle : m ≤ (2^j)^16) :
    (copies (X.conv Z) m).H - (X.conv Z).H ≤ (2:ℝ)^j * (756000 * (↑(C*n)+(d:ℝ))) := by
  rw [←pow_mul,Nat.mul_comm] at hle
  refine (change_left _ (Y.conv Z) hm).trans ((change_mono _ _ hle).trans ?_)
  have hu := h.dyadic hz ha (16*j)
  rw [pow_mul (126/125:ℝ)] at hu
  exact ((le_add_of_nonneg_right (by positivity)).trans hu).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by norm_num : (126/125:ℝ)^16 ≤ 2) j) (by positivity))

#print axioms Opt.upper
end Fresh
end Cyclic.Orders.NearFour.Exact
end
