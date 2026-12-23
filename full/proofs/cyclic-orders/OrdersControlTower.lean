import OrdersControlCut

/-!
# Iterated restriction along a tower of partial spectra

Every reduction replaces one outer parameter by a primitive restriction
of the averaging directions. The offsets and codimensions are local to
the current torus. No bound on the original dimension is used.
-/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory
set_option autoImplicit false

namespace Cut

def budget (a b : ℕ) := a + b*a^b + b + b*a

lemma budget_bounds {a b : ℕ} (ha : 1 ≤ a) :
    1 ≤ budget a b ∧ b*a ≤ budget a b ∧
      ∀ n : ℕ, 2 ≤ n → a*n^a + b*(a*n)^b ≤ budget a b*n^(budget a b) := by
  unfold budget
  refine ⟨by omega,by omega,?_⟩
  intro n hn
  let C := a + b*a^b + b + b*a
  have h₁ := Nat.pow_le_pow_right (show 0 < n by omega) (show a ≤ C by unfold C;omega)
  have h₂ := Nat.pow_le_pow_right (show 0 < n by omega) (show b ≤ C by unfold C;omega)
  rw [mul_pow,← Nat.mul_assoc]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Cut

/-- Formulation in which the only additional data for one step are
the square identities, permitting arbitrary choices of torus at
intermediate stages. The zeroth step requires no family hypothesis. -/
theorem tower_squares (j r : ℕ) (hp : ∀ k < r, Pick (j+k)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ F : ∀ k : ℕ, Args (j+k) X → X → ℂ,
        (∀ k < r, Family (F k)) →
        (∀ k < r, ∀ {u : ℕ} (a : Torus u →+ X), Measurable a →
          score m a (F (k+1)) = squares m a (F k)) →
        eps n ≤ score m i (F r) →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧
            eps (C*n) ≤ score m (i.comp K.torus) (F 0) := by
  induction r with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro n t _ X _ _ _ _ m _ _ _ i _ F _ _ h
    exact ⟨t,Primitive.id t,by omega,by rw [Cut.unchanged,one_mul];exact h⟩
  | succ r ih =>
    obtain ⟨a,ha,step⟩ := pick_cut (hp r (by omega))
    obtain ⟨b,_,hprev⟩ := ih (fun k hk => hp k (by omega))
    obtain ⟨hC,hcb,hbd⟩ := Cut.budget_bounds (b := b) ha
    refine ⟨Cut.budget a b,hC,?_⟩
    intro n t hn X _ _ _ _ m _ _ hs i hi F hF he h
    rw [he r (by omega) i hi] at h
    obtain ⟨u,K,hK,hcut⟩ := step hn m hs i hi (F r) (hF r (by omega)) h
    have hn' : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left n ha)
    obtain ⟨v,J,hJ,hbase⟩ := hprev hn' m hs (i.comp K.torus)
      (hi.comp K.torus_measurable) F (fun k hk => hF k (by omega))
      (fun k hk => he k (by omega)) hcut
    refine ⟨v,K.comp J,?_,?_⟩
    · exact le_trans (show t-v ≤ t-u+(u-v) by omega)
        ((Nat.add_le_add hK hJ).trans (hbd n hn))
    rw [Cut.twice]
    refine le_trans (Cut.anti ?_) hbase
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n hcb

#print axioms tower_squares
end Cyclic.Orders.Toral
