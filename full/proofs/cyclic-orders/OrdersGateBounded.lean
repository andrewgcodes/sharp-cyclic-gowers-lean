import OrdersGateCircle

/-! Divide a possibly unbounded real function by a
scale chosen using only its word discrepancies. Its small
residual, rescaled, preserves the exact real word sums. -/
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

lemma eval_div (f : I → ℝ) (d : ℝ) (w : I → ℤ) :
    eval (fun i => f i / d) w = eval f w / d := by
  simp only [eval,zsmul_eq_mul,← mul_div_assoc,Finset.sum_div]

theorem bounded_lift (h : Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    {B : ℝ} (hB : 0 < B) (f : I → ℝ) (hf : f o = 0)
    (ht : ∀ w, Tests A q w → |eval f w| ≤ B) :
    ∃ e : I → ℝ, e o = 0 ∧ (∀ i, |e i| ≤ eps s * (16*B)) ∧
      ∀ w, Tests A n w → eval e w = eval f w := by
  let g := fun i => quotient (f i / (16*B))
  have he (w : I → ℤ) : quotient (eval f w / (16*B)) = eval g w := by
    unfold g
    rw [Menu.eval_map,eval_div]
  have hu (w) (hw : Tests A q w) : |eval f w / (16*B)| ≤ 1/16 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 16*B),div_le_iff₀ (by positivity)]
    linarith only [ht w hw]
  obtain ⟨u,hu₀,hu',hu''⟩ := circle_lift h ho hk hq hs g (by simp [g,hf])
    (fun w hw => ⟨_,he w,hu w hw⟩)
  refine ⟨fun i => u i*(16*B),by simp [hu₀],fun i => ?_,fun w hw => ?_⟩
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 16*B)]
    exact mul_le_mul_of_nonneg_right (hu' i) (by positivity)
  have hn : n ≤ q := by unfold horizon at hq;omega
  have hw' : Tests A q w := ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) hn),hw.2⟩
  have hx := hu'' w hw _ (he w) (hu w hw')
  rw [eq_div_iff (by positivity : 16*B ≠ 0)] at hx
  simpa only [eval,zsmul_eq_mul,sum_mul,mul_assoc] using hx

#print axioms bounded_lift
end Cyclic.Orders.Joint.Test
end
