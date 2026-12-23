import OrdersWideDefs

/-! For sufficiently large bit scales the original
exponential duration absorbs both polynomial ranks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}


lemma rank (hn : 1 ≤ n) (ht : t ≤ n) (hd : d ≤ A*n^3) (he : d₀ ≤ A*n^4) :
    1+d₀+d*t ≤ (1+A+A)*n^4 := by
  have h : d*t ≤ A*n^4 :=
    (Nat.mul_le_mul hd ht).trans_eq (by rw [mul_assoc,← pow_succ])
  have hh : 1 ≤ n^4 := one_le_pow₀ hn
  rw [add_mul,add_mul,one_mul]
  omega

lemma duration (D A : ℕ) :
    ∃ N : ℕ, ∀ {n d d₀ : ℕ}, N ≤ n → 1 ≤ n → d ≤ A*n^3 → d₀ ≤ A*n^4 →
      D*n*(d+d₀)*10000000 < 2^n := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (Extract.eventually_small (D*2*A*10000000+1) 5)
  refine ⟨N,?_⟩
  intro n d d₀ hn hp hd he
  have hu : d+d₀ ≤ 2*(A*n^4) := by
    rw [two_mul]
    exact Nat.add_le_add (hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))) he
  calc
    _ ≤ D*n*(2*(A*n^4))*10000000 := by gcongr
    _ = D*2*A*10000000*n^5 := by ring
    _ < (D*2*A*10000000+1)*n^5 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ 2^n := hN n hn

#print axioms rank
#print axioms duration
end Cyclic.Orders.Joint.Wide
end
