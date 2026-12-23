import OrdersCoupledCompress

/-! All losses in the simultaneous rounding and signed
restoration fit within a fixed power of the common scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
open Smoothed (patch Covers near)
open NearFour.Extract (eventually_small)
open Denom.Exact (IBox ev)
variable {k R t n D A B C b d e : ℕ}

section
lemma expenses (hB : 2 ≤ B) (hk : k ≤ B) (hd : D ≤ B) (hK : K ≤ B)
    (hm : m ≤ B) (hr : r ≤ B) :
    width k D K m r ≤ B^10 ∧ cost k D K m r ≤ B^10 := by
  have hp : 1 ≤ B := by omega
  have h₂ : B^2 ≤ B^5 := Nat.pow_le_pow_right hp (by decide)
  have h₁ : B ≤ B^6 := Nat.le_self_pow (by decide) _
  have h₄ : B^5 ≤ B^6 := Nat.pow_le_pow_right hp (by decide)
  have hu : 15*B^6 ≤ B^10 := by
    rw [show B^10 = B^4*B^6 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 15 ≤ 2^4).trans (Nat.pow_le_pow_left hB _))
  constructor
  · calc
      _ ≤ width B B B B B := by unfold width;gcongr
      _ = B^3+6*B^6 := by unfold width;ring
      _ ≤ 15*B^6 := by have := Nat.pow_le_pow_right hp (by decide : 3 ≤ 6);omega
      _ ≤ _ := hu
  calc
    _ ≤ cost B B B B B := by unfold cost;gcongr
    _ = B+2*B^2+12*B^5 := by unfold cost;ring
    _ ≤ 15*B^6 := by omega
    _ ≤ _ := hu

lemma smaller_scale (hn : 30 ≤ n) :
    2 ≤ (2:ℕ)^(n/5) ∧ (2^(n/5))^5 ≤ (2:ℕ)^n ∧ (2:ℕ)^n ≤ (2^(n/5))^6 := by
  rw [← pow_mul,← pow_mul]
  exact ⟨Nat.le_self_pow (by omega) _,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

lemma threshold (A C : ℕ) :
    ∃ N : ℕ, ∀ {n t d e : ℕ}, N ≤ n → t ≤ n → d ≤ A*n^3 → e ≤ A*n^4 →
    30 ≤ n ∧ 2*(C*n*(1+e+d*t)) ≤ 2^n ∧ 90*C*(1+e+d*t)+1 ≤ (2^(n/5))^3 := by
  let L := 1+A+A
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (eventually_small (2*C*L) 5)
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.1 (eventually_small ((90*C*L+1)^2) 8)
  refine ⟨30+N+N',?_⟩
  intro n t d e hn ht hd he
  have hp : 30 ≤ n := by omega
  have hw : 1+e+d*t ≤ L*n^4 := Wide.rank (by omega) ht hd he
  refine ⟨hp,?_,?_⟩
  · apply le_trans _ (hN n (by omega))
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (C*n) hw)).trans_eq (by ring)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have hu : 90*C*(1+e+d*t)+1 ≤ (90*C*L+1)*n^4 := by
    rw [add_mul (90*C*L),one_mul,mul_assoc (90*C)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (one_le_pow₀ (by omega))
  calc _ ≤ ((90*C*L+1)*n^4)^2 := Nat.pow_le_pow_left hu 2
       _ = (90*C*L+1)^2*n^8 := by ring
       _ ≤ 2^n := hN' n (by omega)
       _ ≤ _ := by rw [← pow_mul ((2:ℕ)^(n/5))];exact (smaller_scale hp).2.2

#print axioms expenses
#print axioms threshold
end

end Cyclic.Orders.Joint.Coupled
end
