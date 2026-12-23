import OrdersGateBounded

/-! For an integral discrepancy, correction preserves all
shorter word sums and adds at most the requested tolerance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour.Metric (quotient quot_int residue_unique)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J k s n : ℕ} {A : I → Z m} {z : W → I} {o : I}

theorem correct (h : Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (f : I → ℝ) (hf : f o = 0)
    (ht : ∀ w, Tests A q w → quotient (eval f w) = 0) :
    ∃ (L : Z m →+ ℝ) (e : I → ℝ), e o = 0 ∧ (∀ i, |e i-f i| ≤ eps s) ∧
      (∀ i, quotient (e i) = quotient (L (A i))) ∧
      ∀ w, Tests A n w → eval e w = eval f w := by
  have hu : Flat (2^q) A f := by
    intro w hw hv
    have h₀ : |(0:ℝ)| ≤ 1/16 := by norm_num
    rw [center_eq ((ht w ⟨hw,hv⟩).trans (map_zero quotient).symm) h₀]
    exact h₀
  obtain ⟨L,u,hu₀,h₁,h₂,h₃⟩ := match_errors h ho hk hq hs hf hu
  refine ⟨L,fun i => f i - u i,by simp [hf,hu₀],fun i => ?_,h₂,fun w hw => ?_⟩
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg];exact h₁ i
  have hn : n ≤ q := by unfold horizon at hq;omega
  have hw' : Tests A q w := ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) hn),hw.2⟩
  rw [Menu.eval_sub,h₃ w hw 0 ((ht w hw').trans (map_zero quotient).symm) (by norm_num),sub_zero]

#print axioms correct
end Cyclic.Orders.Joint.Test
end
