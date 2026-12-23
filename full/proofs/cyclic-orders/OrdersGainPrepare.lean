import OrdersGainScale

/-! Compare the initial scales with one dyadic budget
for the table estimate. This does not impose an upper bound
on the future period threshold. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gain
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]


variable {m c R e J v w r₀ : ℕ}

lemma usable (ht : 1 ≤ t) (hb : 2 ≤ b) (h : allowance m c r₀ R e J v w ≤ s) :
    Ready (s*t^b) t (m*t^b) (c*t^b) (r₀*t^(b+1)) (R*t^(2*b+2))
      (e*t^b) (J*t^b) (v*t^b) (w*t^b) := by
  have hb' := Nat.le_self_pow (show b ≠ 0 by omega) t
  have ht' := ht.trans hb'
  unfold allowance at h
  have hs : 1 ≤ s := by omega
  refine ⟨hb'.trans (Nat.le_mul_of_pos_left _ hs),?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply (alphabet_rate ht m c b).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ ((show 3*((c*9+2)*m) ≤ s by omega).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) s))
  · apply (words_rate ht hb m r₀ R).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ ((show (1+m+m)*(3*r₀)+2*R ≤ s by omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) s))
  have hh := Nat.mul_le_mul_right (t^b) (show c*9+e+J+w+12 ≤ s by omega)
  simp only [add_mul,mul_right_comm c 9] at hh
  unfold Corners.digits
  omega

theorem eventually_rank (C : ℕ) :
    ∃ n : ℕ, ∀ t ≥ n, 1 ≤ t → rank C t + 1 ≤ 2^t := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small (2*C+2+1) 3)
  refine ⟨n,?_⟩
  intro t ht ht'
  apply le_trans _ (hn t ht)
  rw [add_mul,one_mul]
  exact Nat.add_le_add le_rfl (Nat.one_le_pow _ _ ht')

#print axioms usable
#print axioms eventually_rank
end Cyclic.Orders.Joint.Gain
end
