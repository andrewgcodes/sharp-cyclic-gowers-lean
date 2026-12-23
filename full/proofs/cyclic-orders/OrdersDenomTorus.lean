import OrdersDenomTorusSample
import OrdersCoordCorr

/-! Transfer a prescribed partial-frequency selection to one translated
finite grid, then back to the original law. The finite graph bound is
needed only once, with constant coefficient one. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp UnitAddTorus Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X H : Type} [AddCommGroup X] [AddCommGroup H] {J n t : ℕ}

namespace GridTest

theorem lower {Y : Type} [Fintype Y] [Nonempty Y]
    (E : Y → Prop) (p : Y → ℝ) (he : eps (2*n) ≤ Cube.pr E)
    (hp : ∀ a, E a → eps n ≤ p a) :
    eps (3*n) ≤ ‖𝔼 a, if E a then (p a : ℂ) else 0‖ := by
  have h : eps (3*n) = eps (2*n) * eps n := by
    rw [eps,eps,eps,div_mul_div_comm,one_mul,← pow_add,show 3*n = 2*n+n by omega]
  rw [h]
  refine (mul_le_mul_of_nonneg_right he (by unfold eps; positivity)).trans ?_
  apply le_trans _ (Complex.re_le_norm _)
  rw [Gowers.pr_expect,expect_mul,Complex.re_expect]
  refine expect_le_expect fun a _ => ?_
  by_cases ha : E a
  · simpa only [ha,if_true,Complex.ofReal_re,one_mul] using hp a ha
  · simp [ha]

variable [Fintype H] [MeasurableSpace X] [MeasurableAdd₂ X]
  (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
  (i : Torus t →+ X) (hi : Measurable i) (F : Args J X → X → ℂ)
  (b : H →+ X) (u : Args J X) (E : Args J H → Prop) (γ : Args J H → Z t)

include hi in
theorem realize (hF : Family F) (he : eps (2*n) ≤ Cube.pr E)
    (hp : ∀ a, E a → eps n ≤ power m i (F (chunk b u a)) (γ a)) :
    ∃ T : Torus t → Gowers.Slots J → H → ℂ,
      (∀ v w x, ‖T v w x‖ ≤ 1) ∧ (∀ w x, Measurable fun v => T v w x) ∧
        eps (3*n) ≤ ∫ v, ‖Gowers.form (mixedR J E γ (fun _ => 1) v) (T v)‖ ∂haar t := by
  obtain ⟨D,hm,hb,ht⟩ := hF.test
  have h := total_mean m i b u E γ D F hi hF ht
    (fun a => power_corr m i hi hF.meas.of_uncurry_left (hF.unit (chunk b u a)) (γ a))
  have hle := lower E (fun a => power m i (F (chunk b u a)) (γ a)) he hp
  rw [← h] at hle
  obtain ⟨x,hx⟩ := pick i b u E γ D m hi hm hb hle
  exact ⟨test i b u D x,test_bound i b u D hb x,test_meas i b u D hi hm x,hx⟩

end GridTest

theorem select_labels (J : ℕ) (h : MixedFinite J) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ (i : Torus t →+ X), Measurable i → ∀ F : Args J X → X → ℂ, Family F →
      ∀ (E : Args J X → Prop) (γ : Args J X → Z t),
      MeasurableSet {a | E a} → Measurable γ → (Set.range γ).Finite →
      eps n ≤ (law m J).real {a | E a} → (∀ a, E a → eps n ≤ power m i (F a) (γ a)) →
      ∃ W : Finset (Z t), rank W ≤ C*n^C ∧
        eps (C*n) ≤ (law m J).real {a | E a ∧ γ a ∈ W} := by
  obtain ⟨c,hc,h⟩ := h
  let C := c*3^c + (3*c+1)
  have h₁ : c*3^c ≤ C := Nat.le_add_right _ _
  have h₂ : 3*c+1 ≤ C := Nat.le_add_left _ _
  refine ⟨C,by omega,?_⟩
  intro n t hn Y _ _ _ _ m _ _ hs i hi F hF E γ hE hγ hf he hp
  obtain ⟨A,hA,ha,b,u,hd,hW⟩ := GridTest.sample_event m hs E γ hE hγ hf he hn hc
  let P := fun a => E (chunk b u a)
  let g := fun a => γ (chunk b u a)
  obtain ⟨T,hT,hM,hv⟩ := GridTest.realize m i hi F b u P g hF hd
    (fun a => hp (chunk b u a))
  obtain ⟨W,hw,hw'⟩ := h (n:=3*n) (by omega) P g (fun _ => 1) T (by simp) hT hM hv
  refine ⟨W,hw.trans ?_,(GridTest.smaller (Nat.mul_le_mul_right n h₂)).trans (hW W hw')⟩
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms GridTest.realize
#print axioms select_labels
end Cyclic.Orders.Toral
end
