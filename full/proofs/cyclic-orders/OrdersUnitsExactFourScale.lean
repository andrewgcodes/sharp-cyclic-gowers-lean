import OrdersUnitsExactFourParameter
import OrdersPaperBounds

/-! A dyadic theorem with parameter exponents b,e gives the real
logarithmic dimension exponent e/b and a normalized readout, for all
cyclic orders. This retains least period, both quotient metrics, and
both height bounds in the two sign conventions. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {b e : ℕ}

theorem Dyadic.normalized (h : Dyadic b e) (hb : 1 ≤ b) {E : ℝ} (he : (e:ℝ)/b ≤ E) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^E ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨Parameter.constant b e C,Parameter.one _ _ _ hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨t,ht,hη,hdim,hcorr⟩ := Parameter.scale hb he C hδ (hu.trans (Gowers.U_one_bound _ hf))
  obtain ⟨d,hd,G,hstep,hG,a,ha,hret,F,L,hl,hw,hf',hρ⟩ := H t ht N f hf (hη.trans hu)
  exact ⟨d,(Nat.cast_le.mpr hd).trans hdim,G,hstep,hG,(G.rationality_iff _).mpr hG.lie_height,
    (G.presentation_iff _).mpr (by simpa using hG.group_height),a,ha,hret,F,L,hl,hw,hf',
    hcorr.trans hρ⟩

theorem Dyadic.normalized_paper (h : Dyadic b e) (hb : 1 ≤ b) {E : ℝ} (he : (e:ℝ)/b ≤ E) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^E ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,hC,H⟩ := h.normalized hb he
  refine ⟨C,hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hret,F,L,hl,_,hf',hρ⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hstep,hG,G.paper_presentation hG,a,ha,hret,fun x => conj (F x),L,
    G.conjugate hl,fun x => by rw [Complex.norm_conj]; exact hf' x,hρ⟩

theorem normalized_of_dyadic (h : Dyadic 8 16) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2:ℕ) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  simpa only [Real.rpow_natCast] using
    h.normalized (by decide) (E := ((2:ℕ):ℝ)) (by norm_num)

theorem normalized_paper_of_dyadic (h : Dyadic 8 16) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2:ℕ) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  simpa only [Real.rpow_natCast] using
    h.normalized_paper (by decide) (E := ((2:ℕ):ℝ)) (by norm_num)

theorem combined_of_dyadic (h : Dyadic 8 16) : Goal.Combined 4 := by
  obtain ⟨C,hC,H⟩ := normalized_of_dyadic h
  refine ⟨C,fun _ => 1,hC,fun _ => le_rfl,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hret,F,L,hl,hw,hf',hρ⟩ := H N δ hδ f hf hu
  have hL : (L:ℝ) ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg (F (G.project 0)))).trans (hf' _)
  have hF (x) : ‖F x‖ ≤ 1 := (le_add_of_nonneg_right L.coe_nonneg).trans (hf' x)
  exact ⟨d,hd,G,hstep,hG,a,ha,fun _ => hret,F,L,hL,hF,hl,hw,fun _ => hf',hρ⟩

theorem normalized_epsilon_of_inverse (h : ∀ b, 1 ≤ b → Inverse b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2+ε) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨j,hj,he⟩ := Parameter.exponent hε
  exact Dyadic.normalized (h j hj) hj he

theorem normalized_paper_epsilon_of_inverse (h : ∀ b, 1 ≤ b → Inverse b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2+ε) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨j,hj,he⟩ := Parameter.exponent hε
  exact Dyadic.normalized_paper (h j hj) hj he

#print axioms Dyadic.normalized
#print axioms Dyadic.normalized_paper
#print axioms normalized_of_dyadic
#print axioms normalized_paper_of_dyadic
#print axioms combined_of_dyadic
#print axioms normalized_epsilon_of_inverse
#print axioms normalized_paper_epsilon_of_inverse
end Cyclic.Orders.NearFour
end
