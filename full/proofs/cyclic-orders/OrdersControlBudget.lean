import OrdersDefs

/-!
# Balancing the exceptional probability and the rank estimate

For a fixed derivative there are at most exponentially many probes.
Using a tail parameter linear in the input bit scale absorbs them all.
The resulting squared threshold times the dimension of one listed
space remains polynomial in that same scale.
-/
noncomputable section
namespace Cyclic.Orders.Geometric
set_option autoImplicit false
variable {L R₀ C₀ n : ℕ}

lemma list_rank (hn : 2 ≤ n) (hr : R₀ ≤ C₀*n^C₀) : R₀+1 ≤ (C₀+1)*n^C₀ := by
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add hr (Nat.one_le_pow _ _ (by omega))

lemma probe_count (hn : 2 ≤ n) (hl : L ≤ 2^(C₀*n)) (hr : R₀ ≤ C₀*n^C₀) :
    L*(R₀+1) ≤ 2^(3*C₀*n) := by
  have hc : C₀+1 ≤ 2^C₀ := Nat.lt_two_pow_self
  have hv : n ≤ 2^n := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^(C₀*n) * (2^C₀ * (2^n)^C₀) := Nat.mul_le_mul hl
      ((list_rank hn hr).trans (Nat.mul_le_mul hc (Nat.pow_le_pow_left hv _)))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma exp_cost (A : ℝ) (hn : 2 ≤ n) (hl : L ≤ 2^(C₀*n)) (hr : R₀ ≤ C₀*n^C₀) :
    (L:ℝ)*(R₀+1)*Real.exp (-((A+3*C₀)*n)) ≤ Real.exp (-(A*n)) := by
  have h : (L:ℝ)*(R₀+1) ≤ Real.exp (3*C₀*n) := by
    calc
      _ ≤ (2:ℝ)^(3*C₀*n) := by exact_mod_cast probe_count hn hl hr
      _ ≤ Real.exp 1 ^ (3*C₀*n) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul];push_cast;rw [mul_one]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma entropy_budget {η : ℝ} (C₀ : ℕ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ x : ℝ, x ≤ (C₀:ℝ)*n →
      (x+1) / (A*n) ≤ η/4 := by
  refine ⟨4*((C₀:ℝ)+1)/η,by positivity,?_⟩
  intro n hn x hx
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [div_le_iff₀ (by positivity),show η/4*(4*((C₀:ℝ)+1)/η*n) = ((C₀:ℝ)+1)*n by
    field_simp]
  linarith

lemma absorb (k : ℕ) (a : ℝ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n R : ℕ}, 2 ≤ n → (R:ℝ) ≤ a * (n:ℝ)^k → R+1 ≤ C*n^C := by
  let C := max (k+1) ⌈a+1⌉₊
  have hk : k ≤ C := (Nat.le_succ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
  have hA : a+1 ≤ (C:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro n R hn hr
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : (R:ℝ)+1 ≤ (C:ℝ)*(n:ℝ)^C := by
    calc
      _ ≤ (a+1)*(n:ℝ)^k := by rw [add_mul,one_mul];exact add_le_add hr (one_le_pow₀ h)
      _ ≤ _ := mul_le_mul hA (pow_le_pow_right₀ h hk) (by positivity) (by positivity)
  exact_mod_cast hh

theorem poly_bound (C₀ b K : ℕ) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n R R₀ : ℕ}, 2 ≤ n → R₀ ≤ C₀*n^C₀ →
      δ*R/2 ≤ ((R₀:ℝ)+1) * (2*((K:ℝ)*(1+s*n)^b))^2 → R+1 ≤ C*n^C := by
  let a : ℝ := 2/δ * (((C₀:ℝ)+1)*(2*(K*(1+s)^b))^2)
  obtain ⟨C,hC,habs⟩ := absorb (C₀+b*2) a
  refine ⟨C,hC,?_⟩
  intro n R R₀ hn hr he
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : (R₀:ℝ)+1 ≤ ((C₀:ℝ)+1)*(n:ℝ)^C₀ := by exact_mod_cast list_rank hn hr
  have ht : 1+s*n ≤ (1+s)*n := by linarith
  apply habs hn
  calc
    (R:ℝ) = 2/δ*(δ*R/2) := by field_simp
    _ ≤ 2/δ * ((((C₀:ℝ)+1)*(n:ℝ)^C₀) * (2*((K:ℝ)*((1+s)*n)^b))^2) := by
      apply mul_le_mul_of_nonneg_left (he.trans _) (by positivity)
      gcongr
    _ = a * (n:ℝ)^(C₀+b*2) := by unfold a; rw [pow_add,pow_mul,mul_pow (1+s) (n:ℝ) b];ring

#print axioms exp_cost
#print axioms entropy_budget
#print axioms poly_bound
end Cyclic.Orders.Geometric
