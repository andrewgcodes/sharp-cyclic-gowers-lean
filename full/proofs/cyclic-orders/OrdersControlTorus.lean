import OrdersControlTower
import OrdersGowersScore
import OrdersGowersAverage

/-!
# Projection induction for arbitrary families and ordinary Haar cubes

The score at a positive order is exactly the sum of squared partial
masses one level down. The family identity is needed only at levels
where frequencies are selected.
-/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory
set_option autoImplicit false

theorem project_tower (j r : ℕ) (hp : ∀ k < r, Pick (j+k)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ F : ∀ k : ℕ, Args (j+k) X → X → ℂ,
        (∀ k < r, Family (F k)) → (∀ k < r, F (k+1) = more (F k)) →
        eps n ≤ score m i (F r) →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧
            eps (C*n) ≤ score m (i.comp K.torus) (F 0) := by
  obtain ⟨C,hC,hh⟩ := tower_squares j r hp
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi F hf he h
  refine hh hn m hs i hi F hf ?_ h
  intro k hk u a ha
  rw [he k hk]
  exact score_more m ha (hf k hk).meas (hf k hk).unit

/-- For a family without the cube identity at its initial level we
can still stop before the last selection and recover its squares. -/
theorem project_squares (j r : ℕ) (hp : ∀ k < r, Pick (j+1+k)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ G : Args j X → X → ℂ,
        Measurable (Function.uncurry G) → (∀ a x, ‖G a x‖ ≤ 1) →
        ∀ F : ∀ k : ℕ, Args (j+1+k) X → X → ℂ, F 0 = more G →
          (∀ k < r, Family (F k)) → (∀ k < r, F (k+1) = more (F k)) →
          eps n ≤ score m i (F r) →
            ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧
              eps (C*n) ≤ squares m (i.comp K.torus) G := by
  obtain ⟨C,hC,hh⟩ := project_tower (j+1) r hp
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi G hg hb F h0 hf he h
  obtain ⟨u,K,hK,hb'⟩ := hh hn m hs i hi F hf he h
  rw [h0,score_more m (i := i.comp K.torus) (hi.comp K.torus_measurable) hg hb] at hb'
  exact ⟨u,K,hK,hb'⟩

/-- Compression from the (r+1)-cube integral, with arbitrary initial
averaging directions and unrestricted ambient steps. -/
theorem ordinary (r : ℕ) (hp : ∀ k < r, Pick k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ f : X → ℂ, Measurable f →
        (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg m (r+1) f‖ →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧
            eps (C*n) ≤ energy m (i.comp K.torus) f := by
  obtain ⟨C,hC,hh⟩ := project_tower 0 r (fun k hk => by simpa using hp k hk)
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi f hf hb h
  have hstart : eps n ≤ score m i (derivs (J := 0+r) f) := by
    rw [zero_add]
    exact h.trans (avg_le_score m r hi hf hb)
  obtain ⟨u,K,hK,hf'⟩ := hh hn m hs i hi (fun k => derivs (J := 0+k) f)
    (fun _ _ => derivs_family _ hf hb) (fun k _ => derivs_succ (0+k) f) hstart
  rw [score_zero] at hf'
  exact ⟨u,K,hK,hf'⟩

#print axioms project_tower
#print axioms project_squares
#print axioms ordinary
end Cyclic.Orders.Toral
