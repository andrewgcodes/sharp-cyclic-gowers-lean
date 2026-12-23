import OrdersControlSliceScore

/-!
# Pure slices with a scalar commutation law

Start with a slice average of order k and stop with the squared
partial spectral masses of the original slices. For k = 2 there are
no selection steps. All newly chosen directions are primitive in the
initial torus, independently of injectivity of the original action.
-/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory
set_option autoImplicit false

theorem pure_project (k : ℕ) (hk : 2 ≤ k) (hp : ∀ J < k, Pick J) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ f : X → X → ℂ,
        Measurable (Function.uncurry f) → (∀ a x, ‖f a x‖ ≤ 1) →
        (∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Gowers.delta y (f a) x = c * Gowers.delta a (f y) x) →
        eps n ≤ (∫ a, ‖avg m k (f a)‖ ∂m) →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧
            eps (C*n) ≤ ∫ a, ∑' l, power m (i.comp K.torus) (f a) l ^ 2 ∂m := by
  obtain ⟨C,hC,hh⟩ := project_tower 2 (k-2) (fun j hj => hp _ (by omega))
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi f hf hb ht he
  have hstart : eps n ≤ score m i (Slices.stage f (2+(k-2))) := by
    rw [show 2+(k-2) = k by omega]
    refine he.trans ?_
    cases k with
    | zero => omega
    | succ j => exact Slices.start m i hi j hf hb
  obtain ⟨u,K,hK,hend⟩ := hh hn m hs i hi (fun j => Slices.stage f (2+j))
    (fun j _ => Slices.family hf hb ht (by omega))
    (fun j _ => Slices.stage_more (2+j) (by omega)) hstart
  exact ⟨u,K,hK,hend.trans_eq (Slices.finish m (i.comp K.torus) (hi.comp K.torus_measurable) hf hb)⟩

#print axioms pure_project
end Cyclic.Orders.Toral
