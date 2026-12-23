import OrdersQuotDefs
import OrdersCoordIdeal
import OrdersNetworkHaar
import SharpDefs

/-! The induction uses a continuous test rather than a conditional
expectation. The test is bounded by one before taking any quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d e a D E : ℕ} {G : Model d} {J : Model e} {δ η : ℝ}

def Model.Capture (G : Model d) (f : G.Space → ℂ) (D : ℕ) (δ : ℝ) : Prop :=
  ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧ finrank ℚ (VecQ d ⧸ W) ≤ D ∧
    ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧ δ ≤ ‖G.pairing f A‖

def HaarAt (k n D : ℕ) (η : ℝ) : Prop :=
  ∀ {d : ℕ} (G : Model d), G.step = k → ∀ f : G.Readout, (∀ x, ‖f x‖ ≤ 1) →
    eps n ≤ ‖G.meanCube (k+1) f‖ → G.Capture f D η

def HaarBound (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → HaarAt k n (C*n^C) (eps (C*n))

theorem Model.Capture.mono {f : G.Space → ℂ} (h : G.Capture f D δ)
    (hD : D ≤ E) (he : η ≤ δ) : G.Capture f E η := by
  obtain ⟨W,hW,hd,A,hA,hi,hp⟩ := h
  exact ⟨W,hW,hd.trans hD,A,hA,hi,he.trans hp⟩

theorem Model.Capture.transfer {f g : G.Readout} (h : G.Capture g D δ)
    (hT : ∀ W : Submodule ℚ (VecQ d), G.ideal W →
      ∀ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) → G.invariantBy W A →
      ∃ B : G.Readout, (∀ x, ‖B x‖ ≤ 1) ∧ G.invariantBy W B ∧
        G.pairing g A = G.pairing f B) : G.Capture f D δ := by
  obtain ⟨W,hW,hd,A,hA,hi,hp⟩ := h
  obtain ⟨B,hB,hj,hq⟩ := hT W hW A hA hi
  exact ⟨W,hW,hd,B,hB,hj,hp.trans_eq (congrArg norm hq)⟩

theorem Model.pairing_flip (G : Model d) (f g : G.Space → ℂ) :
    ‖G.pairing f g‖ = ‖G.pairing g f‖ := by
  rw [← RCLike.norm_conj (G.pairing f g)]
  simp only [pairing,integral_conj.symm,map_mul,starRingEnd_self_apply,mul_comm]

theorem Model.mixed_bound (G : Model d) (a : ℕ) {F : Vertex a → G.Space → ℂ}
    (hf : ∀ w x, ‖F w x‖ ≤ 1) : ‖G.mixed a F‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hv : ∀ q, ‖G.productAt F q‖ ≤ 1 := by
    intro q
    rw [productAt,norm_prod]
    apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
    intro w _
    simpa [Gowers.twist, apply_ite norm] using hf w (q w)
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall hv)).trans_eq (by simp)

#print axioms Model.Capture.transfer
#print axioms Model.mixed_bound
end Cyclic.Orders.Nil
end
