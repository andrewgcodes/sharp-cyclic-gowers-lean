import SharpObstructionExact
import SharpDirect

/-! The lower bound forces a quadratic logarithm even for an arbitrarily
small fixed positive correlation and an arbitrarily large fixed Lipschitz
budget. The bound is uniform in the choice of readout and orbit. -/
noncomputable section
namespace Cyclic.Sharp
open Coord Obstruction Balance
open scoped Classical NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem dimension_lower (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U 4 (f p)) ∧
      ∀ (M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.PresentationHeight M →
            ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
              (∀ x, ‖F x‖ ≤ 1) → G.WordLipschitz L F →
                η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
                  Real.logb 2 (2/δ)^2 ≤ 8*d := by
  obtain ⟨r,hr,hlo,hhi⟩ := segment_scale hδ hu
  obtain ⟨f,hf,h,hc⟩ := exact_family r hr
  refine ⟨f,hf,fun p _ => hhi.trans (h p),?_⟩
  intro M L η he
  obtain ⟨P,hP⟩ := hc M L (η/2) (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d G hG g hg F hF hl hk
  apply exact_dimension hr hlo.le (by linarith)
  by_contra! hd
  exact (not_lt_of_ge (hk.trans (hP p hp ht d hd G hG g hg F hF hl))) (half_lt_self he)

/-- A lower bound on any proposed uniform dimension budget for the
same periodic linear orbits as the upper theorem. -/
theorem necessary_dimension {δ η : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) (he : 0 < η)
    (M : ℕ) (L : ℝ≥0) (D : ℝ)
    (h : ∀ (p : ℕ) [NeZero p], Nat.Prime p → ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ = 1) →
      δ ≤ Gowers.U 4 f → ∃ d : ℕ, (d:ℝ) ≤ D ∧ ∃ G : Model d, G.PresentationHeight M ∧
        ∃ g : G.Point, g^p ∈ G.lattice ∧ ∃ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) ∧
          LipschitzWith L F ∧ η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖) :
    Real.logb 2 (2/δ)^2 ≤ 8*D := by
  obtain ⟨f,hf,ht,hb⟩ := dimension_lower δ hδ hu
  obtain ⟨P,hP⟩ := hb M L η he
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes P
  let _ : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨d,hd,G,hG,g,hg,F,hF,hl,hc⟩ := h p hprime (f p) (hf p) (ht p)
  obtain ⟨a,rfl⟩ := G.ofVec.surjective g
  obtain ⟨v,hv⟩ := cycle_of_linear ((G.linear_iff a).mpr hg)
  have hid (x : ZMod p) : G.project (v.path x.val) =
      QuotientGroup.mk (G.ofVec a ^ x.val) := by
    rw [← G.ofVec_pow]
    exact G.project_eq.mpr (hv x)
  refine (hP p hprime hp d G hG v.path v.curve F hF (G.word_lipschitz hl) ?_).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  simpa only [hid] using hc

#print axioms dimension_lower
#print axioms necessary_dimension
end Cyclic.Sharp
end
