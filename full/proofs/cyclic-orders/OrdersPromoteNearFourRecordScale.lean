import OrdersCoefficientsNearFourRecord

/-! Let x be a power of two with x² comparable to a fixed multiple of
the input bit count. Each block has x⁸ leaves and the longer tree has
x¹⁶. Its excess information fits under x³/4 in natural units. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Record
open Balls
set_option autoImplicit false
variable {n A x u j L : ℕ}

def mulBase (A : ℕ) := 10^20 * A
def budget (A : ℕ) := (4*mulBase A)^3

lemma dyadic {Q : ℕ} (hQ : 1 < Q) :
    ∃ u : ℕ, 1 ≤ u ∧ Q ≤ (2^u)^2 ∧ (2^u)^2 ≤ 4*Q := by
  have hex : ∃ u : ℕ, Q ≤ (2^u)^2 := by
    refine ⟨Q,(Nat.lt_two_pow_self (n := Q)).le.trans ?_⟩
    exact le_self_pow₀ (Nat.one_le_two_pow) (by decide)
  let u := Nat.find hex
  have he : Q ≤ (2^u)^2 := Nat.find_spec hex
  have hu : u ≠ 0 := by intro h; rw [h,pow_zero,one_pow] at he; omega
  have hh : (2^(u-1))^2 < Q := lt_of_not_ge (Nat.find_min hex (by change u-1 < u; omega))
  refine ⟨u,by omega,he,?_⟩
  calc
    _ = 4 * (2^(u-1))^2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ u),pow_succ]
      ring
    _ ≤ 4*Q := Nat.mul_le_mul_left _ hh.le

lemma base_large (ha : 1 ≤ A) : 10^20 ≤ mulBase A := by
  unfold mulBase
  exact Nat.le_mul_of_pos_right _ ha

lemma budget_large (ha : 1 ≤ A) : 10001*A ≤ budget A ∧ 100000*mulBase A ≤ budget A := by
  have h := base_large ha
  have h₁ : 10001*A ≤ mulBase A := Nat.mul_le_mul_right _ (by norm_num)
  have he : 100000*mulBase A ≤ budget A := by
    have h₂ : 100000 ≤ (mulBase A)^2 := by
      exact le_trans (by norm_num : 100000 ≤ (10^20:ℕ)^2) (Nat.pow_le_pow_left h 2)
    refine (Nat.mul_le_mul_right _ h₂).trans ?_
    rw [budget]
    rw [← pow_succ]
    exact Nat.pow_le_pow_left (by omega) _
  exact ⟨h₁.trans ((show mulBase A ≤ 100000*mulBase A by omega).trans he),he⟩

lemma budget_pos (ha : 1 ≤ A) : 1 ≤ budget A := by
  have := (budget_large ha).1
  omega

lemma class_bound (hx : x^2 ≤ 4*(mulBase A*n)) :
    (x^3)^2 ≤ budget A*n^3 := by
  calc
    _ = (x^2)^3 := by ring
    _ ≤ (4*(mulBase A*n))^3 := Nat.pow_le_pow_left hx _
    _ = budget A*n^3 := by unfold budget; ring

lemma enough_leaves (ha : 1 ≤ A) (hn : 2 ≤ n) (hx : mulBase A*n ≤ x^2) :
    x^3 + budget A*n + 10 ≤ x^8 := by
  have h₀ := (base_large ha).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans hx)
  have h₁ : 1 ≤ x := Nat.pos_of_ne_zero (by intro hz; subst x; norm_num at h₀)
  have h₂ : budget A*n ≤ 64*x^6 := by
    calc
      _ ≤ budget A*n^3 := Nat.mul_le_mul_left _ (le_self_pow₀ (by omega) (by decide))
      _ = 64*(mulBase A*n)^3 := by unfold budget; ring
      _ ≤ 64*(x^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
      _ = 64*x^6 := by ring
  have h₃ : x^3 ≤ x^6 := Nat.pow_le_pow_right h₁ (by decide)
  have h₄ : 1 ≤ x^6 := one_le_pow₀ h₁
  calc
    _ ≤ 75*x^6 := by omega
    _ ≤ x^2*x^6 := Nat.mul_le_mul_right _ (by omega)
    _ = x^8 := by ring

lemma radius_budget (ha : 1 ≤ A) (hx : (2^u)^2 ≤ 4*(mulBase A*n)) :
    expansion^(16*u) + expansion^(16*u) ≤ 2^(budget A*n) := by
  have hu : u+1 ≤ (2^u)^2 := (Nat.lt_two_pow_self (n := u)).trans_le
    (le_self_pow₀ Nat.one_le_two_pow (by decide))
  have h := Nat.mul_le_mul_right n (budget_large ha).2
  rw [Nat.mul_assoc] at h
  have hbase : expansion ≤ 2^240 := by unfold expansion; decide
  rw [← Nat.two_mul]
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase (16*u))).trans
  rw [← pow_mul,← pow_succ']
  have hsmall : u+1 ≤ 4*(mulBase A*n) := hu.trans hx
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms dyadic
#print axioms class_bound
#print axioms enough_leaves
#print axioms radius_budget
end Cyclic.Orders.NearFour.Metric.Record
end
