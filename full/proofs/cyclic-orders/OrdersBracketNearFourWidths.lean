import OrdersBracketNearFourGrid

/-! The cutoff is K⁻⁵ for K=2^n. The effective short radius in
integer basis coordinates can be arbitrarily large, but each such
radius is at most K¹⁰ times its grid period. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {K H : ℕ}

def radius (K : ℕ) := 1 / (K:ℝ)^5

def stride (K : ℕ) (x : ℝ) : ℕ :=
  if x ≤ radius K then ⌊radius K / x⌋₊ else 1

theorem stride_pos {x : ℝ} (hx : 0 < x) : 1 ≤ stride K x := by
  rw [stride]
  split
  · next h => exact Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hx,one_mul]; exact h)
  · exact le_rfl

lemma stride_upper {x : ℝ} (hx : 0 < x) (h : x ≤ radius K) :
    (stride K x:ℝ) * x ≤ radius K := by
  rw [stride,if_pos h]
  exact (le_div_iff₀ hx).mp (Nat.floor_le (by unfold radius; positivity))

theorem short_bound {x : ℝ} {z : ℤ} (hK : 2 ≤ K) (hx : 0 < x) (hs : x ≤ radius K)
    (hz : |(z:ℝ)| * x ≤ (K:ℝ)^4) : |z| ≤ ((K^10 * stride K x:ℕ):ℤ) := by
  have h : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hn : (0:ℝ) < K := by linarith
  have h₁ : (1:ℝ) ≤ stride K x := by exact_mod_cast stride_pos (K := K) hx
  have h₂ : radius K / x ≤ (stride K x:ℝ) + 1 := by
    rw [stride,if_pos hs]
    exact (Nat.lt_floor_add_one _).le
  have h₃ : |(z:ℝ)| ≤ (K:ℝ)^10 * stride K x := by
    calc
      _ ≤ (K:ℝ)^4 / x := (le_div_iff₀ hx).mpr hz
      _ = (K:ℝ)^9 * (radius K / x) := by unfold radius; field_simp
      _ ≤ (K:ℝ)^9 * ((stride K x:ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ (K:ℝ)^9 * ((K:ℝ) * stride K x) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  exact_mod_cast h₃

theorem long_bound {x : ℝ} {z : ℤ} (hK : 2 ≤ K) (hs : radius K < x)
    (hz : |(z:ℝ)| * x ≤ (K:ℝ)^4) : |z| ≤ ((K^9 : ℕ):ℤ) := by
  have hn : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h₀ : 0 < radius K := by unfold radius; positivity
  have h₁ : |(z:ℝ)| ≤ (K:ℝ)^9 := by
    calc
      _ ≤ (K:ℝ)^4 / radius K := (le_div_iff₀ h₀).mpr
        ((mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)).trans hz)
      _ = _ := by unfold radius; field_simp
  exact_mod_cast h₁

def col (K : ℕ) (β : Vec r) : Vec r := if ‖β‖ ≤ radius K then β else 0

lemma box_radius {b : Fin r → Vec r} (hp : ∀ i, 0 < ‖b i‖)
    (hK : 2 ≤ K) (hr : r ≤ K) :
    (∑ i, ((K*K*stride K ‖b i‖:ℕ):ℝ) * ‖col K (b i)‖) ≤ 1/(K:ℝ) := by
  have hn : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0:ℝ) < K := by linarith
  have hb (i : Fin r) : ((K*K*stride K ‖b i‖:ℕ):ℝ) * ‖col K (b i)‖ ≤
      (K:ℝ)*K*radius K := by
    unfold col
    split
    · next h =>
        rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (stride_upper (hp i) h) (by positivity)
    · rw [norm_zero,mul_zero]; unfold radius; positivity
  apply (sum_le_sum (s := univ) fun i _ => hb i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
    (by unfold radius; positivity : 0 ≤ (K:ℝ)*K*radius K)).trans
  unfold radius
  field_simp
  linarith

lemma length_bound (hK : 2 ≤ K) (hr : r ≤ K) (hH : 1 ≤ H) :
    2*(K*K) + r*(K*K*H*K^10+2*(K*K)) ≤ H*K^16 := by
  have ht : 2*(K*K) ≤ H*K^12 := by
    calc
      _ ≤ K*(K*K) := Nat.mul_le_mul_right _ hK
      _ = K^3 := by ring
      _ ≤ K^12 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hH
  have hs : 1+2*K ≤ K^4 := by
    have h₃ : 8 ≤ K^3 := Nat.pow_le_pow_left hK 3
    have h₄ := Nat.mul_le_mul_left K h₃
    rw [pow_succ' K 3]
    omega
  calc
    _ ≤ H*K^12 + K*(H*K^12+H*K^12) := Nat.add_le_add ht
      (Nat.mul_le_mul hr (Nat.add_le_add (by exact le_of_eq (by ring)) ht))
    _ = (1+2*K)*(H*K^12) := by ring
    _ ≤ K^4*(H*K^12) := Nat.mul_le_mul_right _ hs
    _ = H*K^16 := by ring

#print axioms short_bound
#print axioms long_bound
#print axioms box_radius
#print axioms length_bound
end ShortGrid
end Cyclic.Orders.NearFour
end
