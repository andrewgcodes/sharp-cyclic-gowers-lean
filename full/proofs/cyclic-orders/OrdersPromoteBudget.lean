import OrdersPromoteWidth

/-! Uniformly absorb the cost of all shifts into one linear increase
of the dyadic threshold index. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Module
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {d j k n m B : ℕ} {G : Model d}

def constCost (k R : ℕ) : ℕ :=
  2^(k+1) * (2*k+1) * R * 4^(2*k) * 4

def index (k R : ℕ) : ℕ := constCost k R + k + 1

theorem absorb (C : ℕ) (hn : 2 ≤ n) :
    (C:ℝ) * (n:ℝ)^(k-2) * eps ((C+k+1)*n) ≤ eps n := by
  have hp : (C:ℝ) ≤ 2^C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
  have hq : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₁ : C + n*(k-2) + n ≤ (C+k+1)*n := by
    have hc := Nat.mul_le_mul_left C (show 1 ≤ n by omega)
    have hk := Nat.mul_le_mul_left n (show k-2 ≤ k by omega)
    nlinarith
  calc
    _ ≤ (2:ℝ)^C * (2^n)^(k-2) * eps (C + n*(k-2) + n) := by
      have := (eps_pos ((C+k+1)*n)).le
      exact mul_le_mul (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hq _)
        (by positivity) (by positivity)) (eps_le h₁) this (by positivity)
    _ = _ := by rw [eps,eps,pow_add,pow_add,← pow_mul]; field_simp

theorem width_le (R : ℕ) (hn : 2 ≤ n) (hs : G.step = k)
    (hd : finrank ℚ (G.layerQ 2) ≤ R*n^(k-2)) :
    width G (k+1) (2*eps (index k R*n)) ≤ eps n / 2 := by
  have hd' : (finrank ℚ (G.layerQ 2):ℝ) ≤ R*(n:ℝ)^(k-2) := by exact_mod_cast hd
  have hp := eps_pos (index k R*n)
  unfold width price
  rw [hs,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (absorb (k := k) (constCost k R) hn)
  change _ ≤ (constCost k R:ℝ) * (n:ℝ)^(k-2) * eps (index k R*n)
  calc
    _ ≤ (2:ℝ)^(k+1) * (((2*k+1:ℕ):ℝ) * ((R*(n:ℝ)^(k-2)) *
        (4^(2*k) * (2*eps (index k R*n))))) * 2 := by gcongr
    _ = _ := by unfold constCost; push_cast; ring

theorem basic_of_lower (R : ℕ) (hj : 3 ≤ j) (hk : j ≤ k) (hs : G.step = k)
    (ih : FaceLower j ((index k R*2^k)*n) B) :
    Basic G (k+1) j B (2*eps (index k R*n)) := by
  have hl : FaceLower j (index k R*n*2^j) B := by
    intro e H hH f hf hh
    apply ih H hH f hf
    apply le_trans (eps_le _) hh
    rw [mul_right_comm (index k R) n]
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))
  intro s hc x hx
  exact G.uniform_face hj (by omega) hl hx s ∅ (by simp) (by simpa using hc)

theorem eps_half (hn : 2 ≤ n) : eps (2*n) ≤ eps n / 2 := by
  have he : eps (n+1) = eps n / 2 := by rw [eps,eps,pow_succ,div_div]
  rw [← he]
  exact eps_le (by omega)

#print axioms width_le
#print axioms basic_of_lower
end Cyclic.Orders.Nil.Promote
end
