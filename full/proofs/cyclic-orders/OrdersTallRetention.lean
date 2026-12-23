import OrdersTallScale

/-! Apply the original arithmetic halving
schedule with its integer scale chosen from the test
radius. Only the smaller label budget enters retention. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Halve
open NearFour.Exact.Halve.Rates
variable [Scale] {A t m J H C s B : ℕ}


def LargeTall : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2^20 ≤ t → A ≤ t →
    ∀ {L G I : Type} [AddCommGroup L] [AddCommGroup G] (S : Finset L) (P : Finset I),
    S.Nonempty → P.Nonempty → (S-S).card ≤ 2^(A*t^labelExp)*S.card →
    ∀ (M : L →+ (I → G)) (V : Set G), SymmZero V →
    (∀ i ∈ S, HalvingCover (sums (2^(t^wordExp)) (deltas (M i) P)) V (A*t^entropyExp)) →
    Result S P M V (t^wordExp) (C*t^labelExp) (C*t^entropyExp) (C*t^wordExp)

theorem retain_large (hret : Retention) : LargeTall := by
  intro A hA
  obtain ⟨c,hc,h⟩ := hret (A+(2*wordExp+1)) (by omega)
  let C := c + 2^57*A + 2^32
  refine ⟨C,by unfold C;omega,?_⟩
  intro t ht ha L G I _ _ S P hS hP hD M V hv hcov
  obtain ⟨m,hm,hJ,h₁,h₂,h₃⟩ := parameters ht ha
  have hpos : 0 < t := by omega
  let p := plan hm (by exact Nat.mul_pos hA (by positivity)) hJ h₁ h₂
  have hd : (S-S).card ≤ 2^((A+(2*wordExp+1))*t^labelExp)*S.card := by
    exact hD.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨μ,hμ,hcard⟩ := h (n := t^labelExp) (Nat.pow_pos hpos)
    (h₃.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) S hS hd (p.state M V P) (p.initial hP hv hcov)
    (fun r hr μ => p.successor r hr μ)
  refine (p.finish_state hv hμ hcard).mono hv le_rfl ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (by unfold C;omega)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  unfold expCap
  rw [add_comm,pow_add]
  exact Nat.mul_le_mul (by unfold C;omega) h₁

#print axioms retain_large

end Cyclic.Orders.Joint.Tall
end
