import OrdersDenomCompanionScale
import OrdersCoefficients

/-! Scalar-invariant costs. One unit of the discrete allowance has
radius D, with no normalization or division by D. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Coefficients Denom.Exact
open scoped Classical ENNReal
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] {k L d : ℕ} {B : ℝ}

def costBalls (cost : V → ℝ≥0∞) (hzero : cost 0 = 0) (hneg : ∀ x, cost (-x) = cost x)
    (hadd : ∀ x y, cost (x+y) ≤ cost x + cost y) (D : ℝ≥0∞) : Balls V where
  near n x := cost x ≤ (n:ℝ≥0∞)*D
  zero _ := by rw [hzero]; exact bot_le
  inv := by
    intro n x hx
    rw [hneg]
    exact hx
  mono := by
    intro s t x h hx
    exact hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) bot_le)
  triangle := by
    intro s t x y hx hy
    rw [Nat.cast_add,add_mul]
    exact (hadd _ _).trans (add_le_add hx hy)

lemma cost_stable [Module ℚ V] {cost : V → ℝ≥0∞} (hzero : cost 0 = 0)
    (hneg : ∀ x, cost (-x) = cost x) (hadd : ∀ x y, cost (x+y) ≤ cost x + cost y)
    (hsmul : ∀ c : ℚ, c ≠ 0 → ∀ x, cost (c • x) = cost x) (D : ℝ≥0∞) :
    Short.Lift.Stable (costBalls cost hzero hneg hadd D) := by
  intro c n x hx
  by_cases hc : c = 0
  · rw [hc,zero_smul]
    exact (costBalls cost hzero hneg hadd D).zero n
  change cost (c • x) ≤ (n:ℝ≥0∞)*D
  rw [hsmul _ hc]
  exact hx

lemma thick_neg (A : Balls V) (t : ℕ) (P : Fin d → V) (x : V)
    (h : Thick A t (IBox L P) x) : Thick A t (IBox L P) (-x) := by
  obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := h
  exact ⟨-ev P z,⟨fun i => -z i,by simpa only [Int.natAbs_neg] using hz,
    by simp [ev]⟩,by simpa only [neg_sub,neg_sub_neg] using A.inv he⟩

lemma input_cost {cost : V → ℝ≥0∞} (hzero : cost 0 = 0) (hneg : ∀ x, cost (-x) = cost x)
    (hadd : ∀ x y, cost (x+y) ≤ cost x + cost y)
    {D : ℝ≥0∞} {P : Fin d → V} {f : Word k → V} (hb : B ≤ (2:ℝ)^L)
    (h : ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧
      cost (forwardAlt f - ∑ i, z i • P i) ≤ D) :
    Thick (costBalls cost hzero hneg hadd D) 1 (IBox L P) (alt f) := by
  apply alt_of_forward (thick_neg _ _ _)
  obtain ⟨z,hz,he⟩ := h
  refine ⟨ev P z,⟨z,fun i => natAbs_le (hz i) hb,rfl⟩,?_⟩
  change cost (forwardAlt f - ev P z) ≤ ((1:ℕ):ℝ≥0∞)*D
  rwa [Nat.cast_one,one_mul]

lemma scale_power {Q : ℝ} {c C : ℕ} (hq : 1 ≤ Q) (hl : (L:ℝ) ≤ Q) (hc : c ≤ C) :
    ((L^c:ℕ):ℝ) ≤ Q^C := by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hl c).trans (pow_le_pow_right₀ hq hc)

lemma height_power {Q : ℝ} {c C m : ℕ} (hq : 1 ≤ Q)
    (hl : (L:ℝ) ≤ Q) (hc : c ≤ C) (hm : m ≤ 2^(L^c)) :
    (m:ℝ) ≤ (2:ℝ)^(Q^C) := by
  refine le_trans (show (m:ℝ) ≤ (2:ℝ)^(L^c) by exact_mod_cast hm) ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (scale_power hq hl hc)

#print axioms cost_stable
#print axioms input_cost
end Cyclic.Orders.Companion
end
