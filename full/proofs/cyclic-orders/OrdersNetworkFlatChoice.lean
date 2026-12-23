import OrdersNetworkFlat
import OrdersPeel
import Mathlib.MeasureTheory.Integral.Average

/-! Select one offset and cube outside a bad set known to have small
sections. Only the indicator needs Fubini. An exact integral at each
offset is enough to select a large mixed test. -/

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open MeasureTheory Finset Module
open Sharp (Torus Z eps haar rationalMass)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s d r M n : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

lemma choose_good {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : X × Y → Prop) (hm : MeasurableSet {z | bad z}) {ε ρ : ℝ}
    (hs : ∀ x, ν.real {y | bad (x,y)} ≤ ε) (hp : 0 ≤ ρ)
    (L : Y → X → ℂ) (hb : ∀ y x, ‖L y x‖ ≤ 1)
    (hl : ∀ y, ρ + ε < ‖∫ x, L y x ∂μ‖) :
    ∃ y x, ¬ bad (x,y) ∧ ρ ≤ ‖L y x‖ := by
  let B := {z | bad z}
  have hi : Integrable (B.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const _).indicator hm
  obtain ⟨y,hy⟩ := exists_le_integral hi.integral_prod_right
  have hleft (x : X) : (∫ y, B.indicator (1 : X × Y → ℝ) (x,y) ∂ν) ≤ ε :=
    (integral_indicator_one (measurable_prodMk_left (x := x) hm)).trans_le (hs x)
  have hright : (∫ x, B.indicator (1 : X × Y → ℝ) (x,y) ∂μ) ≤ ε := by
    apply hy.trans
    rw [← integral_integral_swap (f := fun x y => B.indicator (1 : X × Y → ℝ) (x,y)) hi]
    exact (integral_mono hi.integral_prod_left (integrable_const ε) hleft).trans_eq (by simp)
  refine ⟨y,?_⟩
  by_contra! h
  have hit : Integrable (fun x => B.indicator (1 : X × Y → ℝ) (x,y)) μ :=
    (integrable_const _).indicator (measurable_prodMk_right (y := y) hm)
  apply (hl y).not_ge
  have hu (x : X) : ‖L y x‖ ≤ ρ + B.indicator (1 : X × Y → ℝ) (x,y) := by
    by_cases he : bad (x,y)
    · rw [Set.indicator_of_mem (show (x,y) ∈ B from he),Pi.one_apply]
      exact (hb y x).trans (le_add_of_nonneg_left hp)
    rw [Set.indicator_of_notMem (show (x,y) ∉ B from he),add_zero]
    exact (h x he).le
  refine (norm_integral_le_of_norm_le ((integrable_const ρ).add hit)
    (Filter.Eventually.of_forall hu)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const ρ) hit,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hright

lemma choose_scale (s c : ℕ) (hc : 1 ≤ c) :
    ∃ b C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      2 ≤ (b*n)*2^s ∧
      eps (b*n) + eps (C*n) < eps (2*2^s) * eps n ∧
      c*((b*n)*2^s)^c ≤ C*n^C ∧
      eps (C*n) + eps (C*n) ≤ eps (c*((b*n)*2^s)) := by
  let b := 2*2^s + 3
  let t := b * 2^s
  let C := c*t^c + c*t + 1
  have h₁ : c ≤ c*t^c := Nat.le_mul_of_pos_right c (by unfold t b; positivity)
  have h₂ : b ≤ c*t := (Nat.le_mul_of_pos_right b (by positivity : 0 < 2^s)).trans
    (Nat.le_mul_of_pos_left _ hc)
  have h₃ : c*t+1 ≤ C := by unfold C;omega
  have h₄ : c*t^c ≤ C := by unfold C;omega
  refine ⟨b,C,by omega,?_⟩
  intro n hn
  have ht : (b*n)*2^s = t*n := by unfold t;ring
  have hp : 2 ≤ t*n := hn.trans (Nat.le_mul_of_pos_left _ (by unfold t b;positivity))
  have hb : 2*2^s+n+2 ≤ b*n := by
    unfold b
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (2*2^s) (by omega : 0 < n)
    omega
  have hhalf (m : ℕ) : eps (m+1) = eps m / 2 := by rw [eps,eps,pow_succ,div_div]
  rw [ht]
  refine ⟨hp,?_,?_,?_⟩
  · have he := eps_le hb
    rw [show 2*2^s+n+2=2*2^s+n+1+1 by omega,hhalf,hhalf] at he
    have hh := eps_le (Nat.mul_le_mul_right n (show b ≤ C by omega))
    have ha : eps (2*2^s) * eps n = eps (2*2^s+n) := by
      rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]
    rw [ha]
    linarith only [he,hh,eps_pos (2*2^s+n)]
  · rw [mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul h₄ (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [← Nat.mul_assoc]
    have hh := Nat.mul_le_mul_right n h₃
    rw [Nat.add_mul,one_mul] at hh
    have hle := eps_le (show c*t*n + 1 ≤ C*n by omega)
    rw [hhalf] at hle
    linarith

#print axioms choose_good
#print axioms choose_scale
end Cyclic.Orders.Nil.Flat
end
