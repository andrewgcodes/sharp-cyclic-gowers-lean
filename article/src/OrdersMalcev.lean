import OrdersMalcevTests

/-! External ordered presentations, with no coordinate law as an
extra hypothesis. The exponent comparison is exact even when step,
height, Lipschitz and correlation budgets depend on the threshold. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def Attainable (s : ℕ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η ∧
      ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
        ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^e ∧ ∃ v : ZMod N → ℂ,
          External d k M L v ∧ η ≤ ‖𝔼 x, f x * conj (v x)‖

theorem attainable_iff (s : ℕ) (e : ℝ) :
    Attainable s e ↔ Goal.CurveAttainable Goal.EitherHeight s e := by
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun δ hδ hd => ?_⟩
    obtain ⟨k,M,L,η,hη,h⟩ := H δ hδ hd
    refine ⟨k,M,L,η,hη,?_⟩
    intro N _ f hf hu
    obtain ⟨d,hd,v,hv,hc⟩ := h N f hf hu
    obtain ⟨u,⟨G,hs,hG,q,hq,F,hb,hl,he⟩,hev⟩ := hv.transport
    refine ⟨d,hd,G,hs,hG,q,hq,F,hb,hl,?_⟩
    simp only [he,hev]
    exact hc
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun δ hδ hd => ?_⟩
    obtain ⟨k,M,L,η,hη,h⟩ := H δ hδ hd
    refine ⟨k,M,L,η,hη,?_⟩
    intro N _ f hf hu
    obtain ⟨d,hd,G,hs,hG,q,hq,F,hb,hl,hc⟩ := h N f hf hu
    have ht : Test d k M L (fun n => F (G.project (q n))) :=
      ⟨G,hs,hG,q,hq,F,hb,hl,fun _ => rfl⟩
    exact ⟨d,hd,_,ht.external,hc⟩

theorem minimum (s : ℕ) (hs : 2 ≤ s) :
    IsLeast {e : ℝ | Attainable s e} ((s-2:ℕ):ℝ) := by
  simp only [attainable_iff]
  exact minimum_segment_exponent s hs

theorem exact_family (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f : Lower.Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^(m*r) ≤ Gowers.U (m+2) (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, d < m*r + (r+1)^m → ∀ v : ZMod p → ℂ, External d k M L v →
            ‖𝔼 x, f p x * conj (v x)‖ ≤ ε := by
  obtain ⟨f,hf,hu,h⟩ := Lower.exact_family m r hm hr
  refine ⟨f,hf,hu,fun k M L ε hε => ?_⟩
  obtain ⟨P,hP⟩ := h k M L ε hε
  refine ⟨P,?_⟩
  intro p _ hp ht d hd v hv
  obtain ⟨u,⟨G,hs,hG,q,hq,F,hb,hl,he⟩,hev⟩ := hv.transport
  simpa only [he,hev] using (hP p hp ht d hd G hs hG F hb hl).1 q hq

theorem lower (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Lower.Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ (d : ℕ) (v : ZMod p → ℂ), External d k M L v →
          η ≤ ‖𝔼 x, f p x * conj (v x)‖ →
            Lower.scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ) := by
  obtain ⟨D,f,hd,hf,hn,hc⟩ := Lower.segment_threshold s hs hδ hu
  refine ⟨f,hf,hn,fun k M L η he => ?_⟩
  obtain ⟨B,hB⟩ := Lower.presentation_bound D k M
  obtain ⟨P,hP⟩ := hc.uniform k (max B M) L (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d v hv hm
  apply hd.trans
  apply Nat.cast_le.mpr
  by_contra! hd'
  obtain ⟨u,⟨G,hs',hG,q,hq,F,hb,hl,heq⟩,hev⟩ := hv.transport
  have hH : G.PresentationHeight (max B M) := by
    intro i j t
    rcases hG with h|h
    · exact (hB hd' G hs' h i j t).trans (Nat.cast_le.mpr (le_max_left _ _))
    exact (h i j t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hε := hP p hp ht d hd' G hs' hH q hq F hb hl
  simp only [heq,hev] at hε
  exact (not_lt_of_ge (hm.trans hε)) (half_lt_self he)

#print axioms attainable_iff
#print axioms minimum
#print axioms exact_family
#print axioms lower
end Cyclic.Orders.Nil.Malcev
end
