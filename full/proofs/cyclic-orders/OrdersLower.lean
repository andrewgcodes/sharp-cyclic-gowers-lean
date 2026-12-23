import OrdersLowerUniform
import OrdersLowerScale
import OrdersGoals

/-! The obstruction has the sharp logarithmic power for every fixed
order. The unit-modulus family is chosen before the competitor step,
rational complexity, Lipschitz bound and positive correlation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open scoped BigOperators NNReal ComplexConjugate
set_option autoImplicit false

theorem threshold_family (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ (D : ℕ) (f : Family), 2 ≤ D ∧
      scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (D:ℝ) ∧
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧ Cancels D f := by
  obtain ⟨m,r,hm,hm',hr,hlo,hhi⟩ := choose_blocks (m := s-2) (by omega) hδ hu
  obtain ⟨f,hf,hn,hc⟩ := lower_family m r hm hr
  have hr' : 1 ≤ m*r := Nat.mul_pos hm hr
  have hpow : 1 ≤ (r+1)^m := Nat.one_le_pow m _ (by omega)
  refine ⟨dim m r,f,by unfold dim; omega,hhi,hf,fun p _ => ?_,hc⟩
  exact hlo.trans ((hn p).trans (Gowers.U_mono (by omega) _))

theorem polynomial_lower (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.step ≤ k → G.PresentationHeight M →
          ∀ g : ZMod p → Vec d, G.Polynomial g →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
          η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ →
            scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ) := by
  obtain ⟨D,f,_,hd,hf,hn,hc⟩ := threshold_family s hs hδ hu
  refine ⟨f,hf,hn,?_⟩
  intro k M L η he
  obtain ⟨P,hP⟩ := hc.uniform k M L (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d G hs' hG g hg F hF hl hm
  apply hd.trans
  apply Nat.cast_le.mpr
  by_contra! hd'
  exact (not_lt_of_ge (hm.trans (hP p hp ht d hd' G hs' hG g hg F hF hl))) (half_lt_self he)

theorem periodic_lower (s : ℕ) (hs : 3 ≤ s) : Goal.PeriodicLower s := by
  refine ⟨scale (s-2),scale_pos _,?_⟩
  intro δ hδ hu
  obtain ⟨f,hf,hn,hc⟩ := polynomial_lower s hs hδ hu
  refine ⟨f,fun p _ x => (hf p x).le,?_⟩
  intro L η he
  obtain ⟨P,hP⟩ := hc (s-1) 1 L η he
  refine ⟨P,fun p _ hp ht => ⟨hn p,?_⟩⟩
  intro d G hk hG a ha F hF hl hm
  obtain ⟨v,rfl⟩ := G.ofVec.surjective a
  have hheight : G.PresentationHeight 1 := (G.presentation_iff 1).mpr (by simpa using hG.group_height)
  apply hP p hp ht d G hk.le hheight _ ((G.linear_iff _).mpr ha).polynomial F hF hl
  simp only [← G.ofVec_pow] at hm
  exact hm

#print axioms threshold_family
#print axioms polynomial_lower
#print axioms periodic_lower
end Cyclic.Orders.Nil.Lower
end
