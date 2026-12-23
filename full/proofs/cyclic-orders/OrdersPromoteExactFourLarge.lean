import OrdersPromoteExactFourLedger
import OrdersNetworkExactFour

/-! Combine the deterministic budget with label retention. The
entropy parameter is t⁸, while the word length is exponential in t⁹. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset Rates
open scoped Classical Pointwise
set_option autoImplicit false
variable {A t m J H : ℕ}

lemma size_parameters (ht : 2^20 ≤ t) (ha : A ≤ t) :
    20 ≤ Nat.log 2 t ∧ A*t^17 ≤ 2^(18*(Nat.log 2 t+1)) ∧
    2^(9*Nat.log 2 t) ≤ t^9 ∧ t^9 ≤ 2^(9*Nat.log 2 t+9) := by
  have hlo := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  have hhi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  refine ⟨Nat.le_log_of_pow_le (by decide) ht,?_,?_,?_⟩
  · rw [Nat.mul_comm 18,pow_mul,pow_succ' _ 17]
    exact Nat.mul_le_mul (ha.trans hhi) (Nat.pow_le_pow_left hhi _)
  · rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left hlo _
  rw [show 9*Nat.log 2 t+9 = (Nat.log 2 t + 1)*9 by ring,pow_mul]
  exact Nat.pow_le_pow_left hhi _

lemma horizon_bound (ht : 2 ≤ t) (hJ : J ≤ 2^(18*(Nat.log 2 t+1))) :
    horizon J ≤ (A+64)*t^8 := by
  have he := Nat.log_mono_right (b := 2) hJ
  rw [Nat.log_pow (by decide : 1 < 2)] at he
  have h₁ := Nat.log_le_self 2 t
  have h₂ := Nat.le_self_pow (by decide : 8 ≠ 0) t
  rw [add_mul]
  unfold horizon
  omega

def Large : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2^20 ≤ t → A ≤ t →
    ∀ {L G I : Type} [AddCommGroup L] [AddCommGroup G] (S : Finset L) (P : Finset I),
    S.Nonempty → P.Nonempty → (S-S).card ≤ 2^(A*t^8)*S.card →
    ∀ (M : L →+ (I → G)) (V : Set G), SymmZero V →
    (∀ i ∈ S, HalvingCover (sums (2^(t^9)) (deltas (M i) P)) V (A*t^17)) →
    Result S P M V (t^9) (C*t^8) (C*t^17) (C*t^9)

theorem large_of_retention (hret : Retention) : Large := by
  intro A hA
  obtain ⟨c,hc,h⟩ := hret (A+64) (by omega)
  let C := c + 2^57*A + 2^32
  refine ⟨C,by unfold C;omega,?_⟩
  intro t ht ha L G I _ _ S P hS hP hD M V hv hcov
  obtain ⟨hm,hJ,h₁,h₂⟩ := size_parameters ht ha
  have hpos : 0 < t := by omega
  let p := plan hm (by exact Nat.mul_pos hA (by positivity)) hJ h₁ h₂
  have hd : (S-S).card ≤ 2^((A+64)*t^8)*S.card := by
    exact hD.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨μ,hμ,hcard⟩ := h (n := t^8) (Nat.pow_pos hpos)
    (horizon_bound (A := A) (by omega) hJ) S hS hd (p.state M V P) (p.initial hP hv hcov)
    (fun r hr μ => p.successor r hr μ)
  refine (p.finish_state hv hμ hcard).mono hv le_rfl ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (by unfold C;omega)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  unfold expCap
  rw [add_comm,pow_add]
  exact Nat.mul_le_mul (by unfold C;omega) h₁

theorem large : Large := large_of_retention retention

#print axioms large
end Cyclic.Orders.NearFour.Exact.Halve
end
