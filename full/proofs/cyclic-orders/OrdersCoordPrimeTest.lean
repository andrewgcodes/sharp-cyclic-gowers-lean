import OrdersCoordApprox
import OrdersControlTransferDefs
import OrdersDescentCorner

/-! The quotient test and its decoder are fixed before the prime or
the orbit is chosen. The corner inequality charges only the mean
modulus of the residual and its uniformity norm. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter
open Sharp (eps)
open scoped ComplexConjugate BigOperators NNReal
set_option autoImplicit false
variable {d e D k n : ℕ} {G : Model d} {J : Model e} {F : G.Readout} {η ε : ℝ}

variable {s : ℕ}

theorem Model.Capture.source (h : G.Capture F D η) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hη : 0 < η) (hs : G.step = s-1) :
    ∃ (Ψ : G.Readout) (T : Transfer.Source), T.Good s D ∧
      (∀ x, ‖Ψ x‖ ≤ 1) ∧ η/2 ≤ ‖G.pairing F Ψ‖ ∧
      ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d), G.Polynomial u →
        ∃ v : ZMod p → Vec T.d, T.G.Polynomial v ∧
          ∀ x, T.F (v x) = Ψ (G.project (u x)) := by
  obtain ⟨e,H,he,hH,π,hπ,A,hA,hL,hp⟩ := h.approximate hf hη
  let Ψ : G.Readout := ⟨fun x => A (hπ.induced x),A.continuous.comp hπ.continuous_induced⟩
  let T : Transfer.Source := ⟨e,H,fun x => A (H.project x)⟩
  refine ⟨Ψ,T,⟨he,hH.trans hs,hL⟩,fun x => hA _,hp,?_⟩
  intro p _ u hu
  exact ⟨π.toFun ∘ u,π.polynomial hu,fun x => (congrArg A (hπ.induced_project (u x))).symm⟩

theorem Model.Capture.source_corner (h : G.Capture F D η) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hη : 0 < η) (hs : G.step = s-1) (hs' : 1 ≤ s) (hε : 0 < ε) :
    ∃ (Ψ : G.Readout) (T : Transfer.Source), T.Good s D ∧
      (∀ x, ‖Ψ x‖ ≤ 1) ∧ η/2 ≤ ‖G.pairing F Ψ‖ ∧
      (∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d), G.Polynomial u →
        ∃ v : ZMod p → Vec T.d, T.G.Polynomial v ∧
          ∀ x, T.F (v x) = Ψ (G.project (u x))) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d),
        G.Polynomial u → ∀ r : ZMod p → ℂ,
          ‖𝔼 x, r x * conj (Ψ (G.project (u x)))‖ ≤
            ε * (𝔼 x, ‖r x‖) + L * Gowers.U s r := by
  obtain ⟨Ψ,T,hT,hb,hp,hu⟩ := h.source hf hη hs
  refine ⟨Ψ,T,hT,hb,hp,hu,?_⟩
  have hcorner := corner_test G Ψ ε hε
  rwa [show G.step+1 = s by omega] at hcorner

theorem HaarAt.source_corner (h : HaarAt k n D η) (hη : 0 < η)
    (G : Model d) (hs : G.step = k) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (he : eps n ≤ ‖G.meanCube (k+1) F‖) (hε : 0 < ε) :
    ∃ (Ψ : G.Readout) (T : Transfer.Source), T.Good (k+1) D ∧
      (∀ x, ‖Ψ x‖ ≤ 1) ∧ η/2 ≤ ‖G.pairing F Ψ‖ ∧
      (∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d), G.Polynomial u →
        ∃ v : ZMod p → Vec T.d, T.G.Polynomial v ∧
          ∀ x, T.F (v x) = Ψ (G.project (u x))) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d),
        G.Polynomial u → ∀ r : ZMod p → ℂ,
          ‖𝔼 x, r x * conj (Ψ (G.project (u x)))‖ ≤
            ε * (𝔼 x, ‖r x‖) + L * Gowers.U (k+1) r :=
  (h G hs F hf he).source_corner hf hη hs (Nat.succ_pos _) hε

theorem HaarBound.source_corner (h : HaarBound k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ F : G.Readout, (∀ x, ‖F x‖ ≤ 1) → eps n ≤ ‖G.meanCube (k+1) F‖ →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (Ψ : G.Readout) (T : Transfer.Source), T.Good (k+1) (C*n^C) ∧
        (∀ x, ‖Ψ x‖ ≤ 1) ∧ eps (C*n+1) ≤ ‖G.pairing F Ψ‖ ∧
        (∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d), G.Polynomial u →
          ∃ v : ZMod p → Vec T.d, T.G.Polynomial v ∧
            ∀ x, T.F (v x) = Ψ (G.project (u x))) ∧
        ∃ L : ℝ, 0 ≤ L ∧ ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d),
          G.Polynomial u → ∀ r : ZMod p → ℂ,
            ‖𝔼 x, r x * conj (Ψ (G.project (u x)))‖ ≤
              ε * (𝔼 x, ‖r x‖) + L * Gowers.U (k+1) r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn d G hs F hf he ε hε
  rw [show eps (C*n+1) = eps (C*n)/2 by unfold eps; rw [pow_succ]; ring]
  exact HaarAt.source_corner (h hn) (by unfold eps; positivity) G hs F hf he hε

#print axioms Model.Capture.source
#print axioms Model.Capture.source_corner
#print axioms HaarAt.source_corner
#print axioms HaarBound.source_corner
end Cyclic.Orders.Nil
