import OrdersNetworkNearFourDefs

/-! The number of draws is fixed before the side exponent. Increasing
the masking length handles small t without increasing the number of
draws or assuming any lower bound on the ambient group. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

def slack : ℝ := 1/10000000
lemma slack_pos : 0 < slack := by unfold slack;norm_num
lemma slack_le : slack ≤ 1 := by unfold slack;norm_num

lemma length (A m : ℕ) (ha : 1 ≤ A) :
    ∃ u : ℕ, 3 ≤ u ∧
      10000000*2*A*(u*(2*m+4)+A+2) < 2^(u-3) := by
  let w := 10000000*2*A*(2*m+4+A+2)
  have hw : 1 ≤ w := by unfold w; change 0 < _; positivity
  let u := 2*w+9
  have hu : 1 ≤ u := by unfold u;omega
  refine ⟨u,by unfold u;omega,?_⟩
  have hd : u*(2*m+4)+A+2 ≤ u*(2*m+4+A+2) := by
    rw [mul_add u (2*m+4+A) 2,mul_add u (2*m+4) A]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_mul_of_pos_left A hu) _)
      (Nat.le_mul_of_pos_left _ hu)
  have h₁ : 10000000*2*A*(u*(2*m+4)+A+2) ≤ w*u :=
    (Nat.mul_le_mul_left _ hd).trans_eq (by unfold w;ring)
  have h₂ : u ≤ w*11 := by unfold u;omega
  calc
    _ ≤ w*(w*11) := h₁.trans (Nat.mul_le_mul_left _ h₂)
    _ < w^2*2^6 := by nlinarith
    _ ≤ (2^w)^2*2^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(u-3) := by rw [← pow_mul,← pow_add,show w*2+6=u-3 by unfold u;omega]

lemma enough {A u D d e t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n)
    (hp : 10000000*2*A*D < 2^(u-3)) (hu : 3 ≤ u)
    (hd : d ≤ A*n) (he : e ≤ A*n*t) :
    (D*n)*(d+e)*10000000 < 2^(u*n) := by
  have hh : d+e ≤ 2*(A*n*n) := by
    rw [two_mul]
    exact Nat.add_le_add (hd.trans (Nat.le_mul_of_pos_right _ hn))
      (he.trans (Nat.mul_le_mul_left _ ht))
  have hmn : u-3+3*n ≤ u*n := by
    have he' := Nat.le_mul_of_pos_right (u-3) hn
    have he'' := Nat.mul_le_mul_right n hu
    rw [Nat.sub_mul] at he'
    omega
  calc
    _ ≤ (D*n)*(2*(A*n*n))*10000000 := by gcongr
    _ = (10000000*2*A*D)*n^3 := by ring
    _ < 2^(u-3)*n^3 := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ 2^(u-3)*(2^n)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ 2^(u*n) := by
      rw [← pow_mul,← pow_add,mul_comm n 3]
      exact Nat.pow_le_pow_right (by decide) hmn

def factor (D A : ℕ) := 1000000*(D*A+1)
lemma contraction {D A b t d : ℕ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hd : d ≤ A*t^b) :
    (((D*(t^b):ℕ):ℝ)*d + slack)/(((factor D A * t:ℕ):ℝ)^(8*b)) + 6*slack ≤ 1/100000 := by
  let K := factor D A
  have hK : 2 ≤ K := by unfold K factor;omega
  have hk : (D*t^b*d+1)*1000000 ≤ (K*t)^(8*b) := by
    have hq : 1 ≤ (t^b)^2 := by change 0 < _;positivity
    calc _ ≤ (D*t^b*(A*t^b)+(t^b)^2)*1000000 := by gcongr
         _ = K*t^(b*2) := by rw [pow_mul];unfold K factor;ring
         _ ≤ K^(8*b)*t^(8*b) := Nat.mul_le_mul
            (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
         _ = _ := (mul_pow K t _).symm
  have hpos : 0 < ((K*t:ℕ):ℝ)^(8*b) := by positivity
  have hq : (((D*(t^b):ℕ):ℝ)*d + slack)/(((K*t:ℕ):ℝ)^(8*b)) ≤ 1/1000000 := by
    rw [div_le_div_iff₀ hpos (by norm_num),one_mul]
    apply le_trans (b:=(((D*t^b:ℕ):ℝ)*d + 1)*1000000)
    · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl slack_le) (by norm_num)
    exact_mod_cast hk
  exact (add_le_add hq le_rfl).trans (by unfold slack;norm_num)

#print axioms enough
#print axioms contraction
end Mask
end Cyclic.Orders.NearFour
end
