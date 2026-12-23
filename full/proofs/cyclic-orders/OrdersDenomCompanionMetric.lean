import OrdersDenomCompanionCost

/-! The metric cube theorem with one denominator for all generators.
Only the values of q on A occur in either the input or the conclusion. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Sharp Coefficients Denom.Exact
open scoped Classical ENNReal
set_option autoImplicit false

theorem metric (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Module ℚ V] (A : H → Prop) (E : Params k H → Prop)
      (q : H → V) (d : ℕ) (K M B : ℝ) (P : Fin d → V) (cost : V → ℝ≥0∞) (D : ℝ≥0∞),
      2 ≤ K → 1 ≤ M → 1 ≤ B → (∀ c, E c → inside A c) → 1/K ≤ Cube.pr E →
      (symbols A q : ℝ) ≤ M → cost 0 = 0 → (∀ x, cost (-x) = cost x) →
      (∀ x y, cost (x+y) ≤ cost x + cost y) →
      (∀ c : ℚ, c ≠ 0 → ∀ x, cost (c • x) = cost x) →
      (∀ c, E c → ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧
        cost (forwardAlt (fun w => q (slot w c)) - ∑ i, z i • P i) ≤ D) →
      ∃ (S : H → Prop) (r N : ℕ) (U : Fin r → V),
        (∀ x, S x → A x) ∧ 1/K^C ≤ Cube.pr S ∧
        (r:ℝ) ≤ (2+d+Real.logb 2 (2*B*M*K))^C ∧ 1 ≤ N ∧
        (N:ℝ) ≤ (2:ℝ)^((2+d+Real.logb 2 (2*B*M*K))^C) ∧
        (∀ i, (∃ y, A y ∧ q y = U i) ∨ ∃ j, P j = U i) ∧
        ∀ x, S x → ∃ z : Fin r → ℤ,
          (∀ i, |(z i:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*B*M*K))^C)) ∧
          cost (q x - ∑ i, z i • ((N:ℚ)⁻¹ • U i)) ≤
            ENNReal.ofReal ((2+d+Real.logb 2 (2*B*M*K))^C)*D := by
  obtain ⟨c,hc,h⟩ := metric_height k
  let C := 2*c
  have hC : 1 ≤ C := by unfold C; omega
  have hc' : c ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro H V _ _ _ _ A E q d K M B P cost D hk' hm hb hi hp hq hzero hneg hadd hsmul he
  obtain ⟨n,L,hn,hnL,hd,hK,_,hM,hB,hL,hret⟩ := scale d hk' hm hb
  let balls := costBalls cost hzero hneg hadd D
  have hb' : Short.Lift.Stable balls := cost_stable hzero hneg hadd hsmul D
  have hs : symbols A q ≤ 2^L := by exact_mod_cast hq.trans hM
  have hpr : eps n ≤ Cube.pr (event (k := k) A q (Thick balls 1 (IBox L P))) :=
    (hK.trans hp).trans (Cube.pr_mono fun x hx =>
      ⟨hi x hx,input_cost hzero hneg hadd hB (he x hx)⟩)
  obtain ⟨S,r,N,U,hS,hρ,hr,hN,hw,hU,hfit⟩ := h hn hnL hd balls hb' A q P hs hpr
  let Q : ℝ := 2+d+Real.logb 2 (2*B*M*K)
  have hQ : 1 ≤ Q := (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)).trans hL
  have hscale := scale_power hQ hL hc'
  refine ⟨S,r,N,U,hS,(hret c C le_rfl).trans hρ,(Nat.cast_le.mpr hr).trans hscale,
    hN,height_power hQ hL hc' hw,hU,?_⟩
  intro x hx
  obtain ⟨y,⟨z,hz,rfl⟩,hy⟩ := hfit x hx
  refine ⟨z,fun i => ?_,?_⟩
  · rw [int_abs]
    exact height_power hQ hL hc' (hz i)
  · change cost (q x - ev (fun i => (N:ℚ)⁻¹ • U i) z) ≤ ((L^c*1:ℕ):ℝ≥0∞)*D at hy
    rw [Nat.mul_one,← ENNReal.ofReal_natCast] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hscale) bot_le)

#print axioms metric
end Cyclic.Orders.Companion
end
