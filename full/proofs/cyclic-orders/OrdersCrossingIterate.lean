import OrdersCrossingPropagate

/-! At each pivot the list index changes from I to I × I.
Induction keeps the numerical choices, the correlation with
the original derivative, and an estimate for every pair of
inputs simultaneously. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}


set_option maxHeartbeats 1400000 in
theorem TestList.iterate (hf : Bdd f) (k : ℕ) :
    ∀ {I : Type} [Fintype I] [Nonempty I] (L : TestList p (r+1) I) {m J : ℕ},
      Fintype.card I ≤ 2^J → requiredSize k m J ≤ p →
      eps m ≤ (𝔼 v, avg f v * conj (L.test v)).re →
      ∃ s : History p, s.length = k ∧ ∃ g : X p (r+2) → ℂ, Bdd g ∧
        eps (finalCost k m) ≤ (𝔼 v, avg f v * conj (g v)).re ∧
        ∀ (δ : ℝ), 0 ≤ δ → ∀ v w, pullCalls s m J (L.tracks k δ) v w →
          ‖g v-g w‖ ≤ (totalFactor k m J:ℝ) * δ := by
  induction k with
  | zero =>
    intro I _ _ L m J _ _ hs
    refine ⟨[],rfl,L.test,L.bounded,hs,?_⟩
    intro δ _ v w he
    rw [totalFactor,Nat.cast_one,one_mul]
    exact L.end_tracks he
  | succ k ih =>
    intro I _ _ L m J hj hp hs
    obtain ⟨d,q,hq⟩ := L.rotate_score hf hj hp hs
    have hsize : requiredSize k (moveCost m) (J+J) ≤ p := by
      rw [requiredSize] at hp
      exact (max_le_iff.mp hp).2
    obtain ⟨s,hlen,g,hg,hscore,hst⟩ :=
      ih (L.rotate m J d q) (next_count hj) hsize hq
    refine ⟨(d,q)::s,by rw [List.length_cons,hlen],g,hg,hscore,?_⟩
    intro δ hδ v w he
    have ht := L.propagate s hδ he
    rw [totalFactor,Nat.cast_mul,mul_assoc]
    exact hst _ (mul_nonneg (Nat.cast_nonneg _) hδ) v w ht

#print axioms TestList.iterate

end Cyclic.Orders.Joint.Crossing
end
