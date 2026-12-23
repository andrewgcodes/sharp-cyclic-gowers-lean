import OrdersDropNearFourDefs
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open Filter

lemma eventually_small (u a : ℕ) :
    ∀ᶠ n : ℕ in atTop, u*n^a ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (show (1:ℝ) < 2 by norm_num)).const_mul
    (u:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  change (u:ℝ)*((n:ℝ)^a/2^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact_mod_cast hn.le

def rankCost (C : ℕ) := 12*(C+1)
def time (C n R : ℕ) := 2*(C+1)*n*R
def widthCost (C D : ℕ) := D*rankCost C + (2*(C+1)+3)
def price (C D : ℕ) := widthCost C D + 2*rankCost C + 1

structure Ready (C D n R : ℕ) : Prop where
  ln : 5 ≤ n
  pos : 1 ≤ R
  power : time C n R ≤ 2^n
  room : 32*(rankCost C * R)*2^(n/2) ≤ 2^n
  width : D*(rankCost C * R+1) ≤ 2^n

lemma threshold (A C D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ R, 1 ≤ R → R ≤ A*n^2 → Ready C D n R := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 5, eventually_small (2*(C+1)*A) 3,
    eventually_small ((32*rankCost C*A)^2) 4, eventually_small (D*(rankCost C*A+1)) 2]
    with n hn h1 h2 h3
  intro R hR hr
  refine ⟨hn,hR,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_left (2*(C+1)*n) hr).trans ?_
    exact le_trans (le_of_eq (by ring)) h1
  · have h : (32*(rankCost C*R))^2 ≤ 2^n := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ hr)) 2).trans ?_
      exact le_trans (le_of_eq (by ring)) h2
    have h' : (2^(n/2))^2 ≤ (2:ℕ)^n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      (by rw [mul_pow,sq (2^n)]; exact Nat.mul_le_mul h h')
  · refine le_trans ?_ h3
    rw [mul_assoc D,add_mul,one_mul,mul_assoc (rankCost C)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
      (Nat.one_le_pow _ _ (by omega)))

variable {C D n R : ℕ}

lemma Ready.duration (h : Ready C D n R) : 1 ≤ time C n R := by
  have hn := h.ln
  have hr := h.pos
  unfold time
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) hr

lemma Ready.enough (h : Ready C D n R) :
    time C n R+3 < n/2*(rankCost C*R) := by
  have hn := h.ln
  have hr := h.pos
  have h1 : 2*n+4 ≤ n/2*12 := by omega
  have h2 := Nat.mul_le_mul_right ((C+1)*R) h1
  have h3 : 1 ≤ (C+1)*R := Nat.mul_pos (Nat.succ_pos _) hr
  unfold time rankCost
  nlinarith only [h2,h3]

lemma Ready.bits (h : Ready C D n R) {r : ℕ} (hr : r ≤ rankCost C*R) :
    (D*(r+1))^(D*r)*2^(time C n R+3) ≤ 2^(n*(widthCost C D*R)) := by
  have hw := (Nat.mul_le_mul_left D (Nat.add_le_add_right hr 1)).trans h.width
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw (D*r))).trans ?_
  rw [← pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hm := Nat.mul_le_mul_left n (Nat.mul_le_mul_left D hr)
  have hp : 1 ≤ n*R := Nat.mul_pos (by have := h.ln; omega) h.pos
  unfold widthCost time
  nlinarith only [hm,hp]

lemma Ready.split_cost (h : Ready C D n R) {r : ℕ} (hr : r ≤ rankCost C*R) :
    widthCost C D*R+2*r+1 ≤ price C D*R := by
  unfold price
  rw [add_mul,add_mul,one_mul,mul_assoc 2]
  have := h.pos
  omega

end Extract
end Cyclic.Orders.NearFour
end
