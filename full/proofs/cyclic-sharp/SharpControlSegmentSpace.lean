import SharpControlSegments

/-! Quotient formulations of cancellation, including competitors with a
fixed Lipschitz bound for the ordered word metric alone. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {D d : ℕ} {G : Model d} {f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ}

lemma linear_of_morphism
    (hc : ∀ (M : ℕ) (L : ℝ≥0) (ε : ℝ), 1 ≤ M → 0 < ε →
      ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
        ∀ d, d < D → ∀ G : Model d, G.PresentationHeight M →
          ∀ g : ZMod p → Vec d, G.Polynomial g → ∀ F : G.Space → ℂ,
            (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
              ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε) :
    LinearCancel D f := by
  intro M L ε hM hL he
  obtain ⟨P,hP⟩ := hc M ⟨L,hL⟩ ε hM he
  refine ⟨P,?_⟩
  intro p _ hp hlt d hd G hG g hg A hA
  obtain ⟨F,heq,hb,hl⟩ := hA.quotient hL
  simpa only [heq] using hP p hp hlt d hd G hG _ hg.polynomial F hb hl

lemma word_decoder {L : ℝ≥0} {F : G.Space → ℂ} (hb : ∀ x, ‖F x‖ ≤ 1)
    (hw : G.WordLipschitz L F) (hd : d ≤ D) :
    G.Decoder 1 ((L:ℝ)*(D:ℝ)) (fun x => F (G.project x)) := by
  have he (x y : G.Space) : dist (F x) (F y) ≤ (L:ℝ)*G.qword x y := by
    let _ := G.wordMetric
    exact LipschitzWith.dist_le_mul hw x y
  refine ⟨fun x => hb _,fun x y => ?_⟩
  rw [← dist_eq_norm_sub,mul_assoc]
  refine (he _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  exact (G.compare_word x y).2.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (G.dist_nonneg _ _))

theorem SegmentCancel.word (hc : SegmentCancel D f) (M : ℕ) (L : ℝ≥0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, 1+3*d < D → ∀ G : Model d, G.PresentationHeight M →
        ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → G.WordLipschitz L F →
            ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε := by
  obtain ⟨P,hP⟩ := hc (max 1 M) ((L:ℝ)*(D:ℝ)) ε (le_max_left _ _) (by positivity) he
  refine ⟨P,?_⟩
  intro p _ hp hlt d hd G hG g hg F hb hw
  have hh : G.PresentationHeight (max 1 M) := fun i j k =>
    (hG i j k).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact hP p hp hlt d hd G hh g hg (fun x => F (G.project x)) (word_decoder (D := D) (G := G) hb hw (by omega))

theorem SegmentCancel.space (hc : SegmentCancel D f) (M : ℕ) (L : ℝ≥0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, 1+3*d < D → ∀ G : Model d, G.PresentationHeight M →
        ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
            ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε := by
  obtain ⟨P,hP⟩ := hc.word M L ε he
  refine ⟨P,?_⟩
  intro p _ hp hlt d hd G hG g hg F hb hl
  exact hP p hp hlt d hd G hG g hg F hb (G.word_lipschitz hl)

#print axioms linear_of_morphism
#print axioms SegmentCancel.word
#print axioms SegmentCancel.space
end Cyclic.Sharp.Obstruction
