import OrdersHaarDefs
import OrdersDenomFactor
import SharpControlProjectionApprox

/-! Continuous quotient witnesses can be uniformly approximated by
Lipschitz unit-disk witnesses before the orbit is chosen. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter
open Sharp (eps)
open scoped ComplexConjugate BigOperators NNReal
set_option autoImplicit false
variable {d e D k n : ℕ} {G : Model d} {J : Model e} {F : G.Readout} {η ε : ℝ}

namespace Model

theorem approximate (G : Model d) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧
      (∃ L : ℝ, 0 ≤ L ∧ G.Decoder 1 L (fun x => A (G.project x))) ∧
      ∀ x, ‖F x - A x‖ ≤ ε := by
  obtain ⟨u,L,hL,hb,he⟩ := Sharp.Transfer.continuous_approx F.continuous hf hε
  refine ⟨⟨u,hL.continuous⟩,hb,⟨L,L.coe_nonneg,fun x => hb _,?_⟩,he⟩
  intro x y
  have hl := hL.dist_le_mul (G.project x) (G.project y)
  rw [dist_eq_norm_sub] at hl
  exact hl

theorem pairing_uniform (G : Model d) {F B A : G.Space → ℂ}
    (hF : Continuous F) (hB : Continuous B) (hA : Continuous A)
    (hf : ∀ x, ‖F x‖ ≤ 1) (he : ∀ x, ‖B x - A x‖ ≤ ε) :
    ‖G.pairing F B - G.pairing F A‖ ≤ ε := by
  have h (g : G.Space → ℂ) (hg : Continuous g) :
      Integrable (fun x => F x * conj (g x)) G.haar :=
    (hF.mul (Complex.continuous_conj.comp hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [pairing,pairing,← integral_sub (h B hB) (h A hA)]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_)
  · simp
  refine Eventually.of_forall fun x => ?_
  simp only [← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (he x)

theorem Capture.approximate (h : G.Capture F D η) (hf : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η) :
    ∃ (e : ℕ) (H : Model e), e ≤ D ∧ H.step = G.step ∧
      ∃ (π : G.Hom H) (hπ : Model.Strict π) (A : H.Readout), (∀ x, ‖A x‖ ≤ 1) ∧
        (∃ L : ℝ, 0 ≤ L ∧ H.Decoder 1 L (fun x => A (H.project x))) ∧
        η/2 ≤ ‖G.pairing F (fun x => A (hπ.induced x))‖ := by
  obtain ⟨W,hW,hD,B,hB,hinv,hcorr⟩ := h
  obtain ⟨e,H,hs,hd,π,hπ,_,b,hb⟩ := G.factor_readout W hW B hinv
  have hu (y : H.Space) : ‖b y‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hb]
    exact hB x
  obtain ⟨A,hA,hL,happrox⟩ := H.approximate b hu (half_pos hη)
  refine ⟨e,H,hd.trans_le hD,hs,π,hπ,A,hA,hL,?_⟩
  have he (x : G.Space) : ‖B x - A (hπ.induced x)‖ ≤ η/2 := by
    rw [← hb]
    exact happrox _
  have hdiff := G.pairing_uniform F.continuous B.continuous
    (A.continuous.comp hπ.continuous_induced) hf he
  have htri := norm_le_norm_sub_add (G.pairing F B) (G.pairing F (fun x => A (hπ.induced x)))
  simp only [Function.comp_def] at hdiff
  linarith only [htri,hdiff,hcorr]

#print axioms approximate
#print axioms pairing_uniform
#print axioms Capture.approximate
end Model
end Cyclic.Orders.Nil
