import SharpControlKernelApprox
import SharpControlFactorTest
import SharpControlQuotSection
import SharpRegularDefs

/-!
# Haar tests directly from sparse quotient data

The compact factor is constructed from the real kernel and the original
lattice. No Mal'cev coordinates for the intermediate quotient are needed.
The same dimension bound is used throughout, and each of the two
approximation steps loses at most half the available correlation.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse MeasureTheory
open Regular (Readout observe pointPair)
open scoped NNReal Matrix ComplexConjugate
set_option autoImplicit false
variable {d r D : ℕ} {G : Model d} {P : Vec d → Prop} {η : ℝ}

/-- Representation of the real kernel by a controlled shift model,
without requiring injectivity or a map of the original lattices. -/
def KernelModel (G : Model d) (P : Vec d → Prop) (D : ℕ) : Prop :=
  ∃ e ≤ D, ∃ J : Model e, J.Rationality 2 ∧ J.PresentationHeight 2 ∧
    ∃ φ : Vec d → Vec e, Filtered G J φ ∧ Continuous φ ∧
      (∀ i, RatVec (φ (axis i 1))) ∧
      (∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y) ∧
      (∀ k, φ k = 0 ↔ P k)

namespace KernelModel
variable (h : KernelModel G P D)
include h

lemma compact_factor : ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧
      ∃ q : G.Space → Y, Represents G P q := by
  obtain ⟨_,_,_,_,_,_,hφ,hc,hq,hd,he⟩ := h
  exact hφ.compact_factor hc (hφ.scaledAxes hq) hd he

lemma approximate {g : G.Space → ℂ} (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (hi : constantAlong G P g) (hη : 0 < η) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧
      ∀ x, ‖g x - Ψ x‖ ≤ η := by
  obtain ⟨_,he,J,hr,hp,φ,hφ,hc',hq,hd,hker⟩ := h
  have hf : OnFibres G φ g := by
    intro x y hxy
    have hk : P (G.mul (G.inv x) y) := (hker _).mp (by rw [hφ.mul,hφ.inv,hxy,J.inv_mul])
    have ht := hi x _ hk
    rw [G.mul_inv_cancel] at ht
    exact ht.symm
  obtain ⟨u,K,hl,hb',hu,ha⟩ := hφ.covered_approx hc' hq hd he hr hp hc hb hf hη
  exact ⟨⟨u,hl.continuous⟩,hb',hu,ha⟩

lemma continuous_test (F : Readout G) (hF : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η)
    {g : G.Space → ℂ} (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) (hi : constantAlong G P g)
    (hc : η/2 ≤ ‖∫ x, F x * conj (g x) ∂G.haar‖) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧ η/4 ≤ ‖pointPair G F Ψ‖ := by
  obtain ⟨Ψ,hb',hu,ha⟩ := h.approximate hg hb hi (by positivity : 0 < η/4)
  have ha' : (∫ x, ‖g x-Ψ x‖ ∂G.haar) ≤ η/4 := by
    apply le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const (η/4))
      (Filter.Eventually.of_forall ha))
    simp
  have he := pairing_stability F.continuous.measurable hF hg.measurable hb
    Ψ.continuous.measurable hb' ha'
  exact ⟨Ψ,hb',hu,by unfold pointPair;linarith⟩

theorem haar_test (F : Readout G) (hF : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η)
    (J : G.Space → ℂ) (hJ : Measurable J) (hb : ∀ x, ‖J x‖ ≤ 1)
    (hi : constantAlong G P J) (hc : η ≤ ‖∫ x, F x * conj (J x) ∂G.haar‖) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧ η/4 ≤ ‖pointPair G F Ψ‖ := by
  obtain ⟨Y,_,hY,q,hq⟩ := h.compact_factor
  obtain ⟨g,hg,hb',hi',hc'⟩ := hq.from_measurable F.continuous.measurable hF hJ hb hi hη hc
  exact h.continuous_test F hF hη hg hb' hi' hc'

theorem haar_test_mass (F : Readout G) (hF : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ x, ‖G.haar[(F : G.Space → ℂ) | kernelSigma G P] x‖^2 ∂G.haar) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧ η/4 ≤ ‖pointPair G F Ψ‖ := by
  obtain ⟨Y,_,hY,q,hq⟩ := h.compact_factor
  obtain ⟨g,hg,hb,hi,hc⟩ := hq.from_mass F.continuous.measurable hF hη hm
  exact h.continuous_test F hF hη hg hb hi hc

end KernelModel

namespace QuotChart
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {τ : ι} {C : ι → Matrix κ κ ℚ} (T : QuotChart G r τ C)

def mass (F : G.Space → ℂ) : ℝ :=
  ∫ x, ‖G.haar[F | kernelSigma G T.Kernel] x‖^2 ∂G.haar

theorem kernel_model (hT : T.Representatives)
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D) : KernelModel G T.Kernel D := by
  obtain ⟨S,_,_,_,_,_,_,_,_,he⟩ := T.adjust hT
  let t := fun i => (C i - (C i)ᵀ).rank
  obtain ⟨M⟩ := Sparse.sparse C t (fun _ => le_rfl)
  obtain ⟨hr,hp⟩ := Shift.heights κ t r τ
  exact ⟨_,hd,_,hr,hp,S.embed M,S.embed_filtered M,S.embed_continuous M,
    fun i => S.embed_rational M (axis_rat i),S.lift_lattice M,
    fun k => (S.kernel_iff M).trans (he k)⟩

theorem haar_test (hT : T.Representatives)
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (F : Readout G) (hF : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η)
    (J : G.Space → ℂ) (hJ : Measurable J) (hb : ∀ x, ‖J x‖ ≤ 1)
    (hi : T.Invariant (fun x => J (G.project x)))
    (hc : η ≤ ‖∫ x, F x * conj (J x) ∂G.haar‖) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧ η/4 ≤ ‖pointPair G F Ψ‖ :=
  (T.kernel_model hT hd).haar_test F hF hη J hJ hb hi hc

theorem haar_test_mass (hT : T.Representatives)
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (F : Readout G) (hF : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η) (hm : η ≤ T.mass F) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe G Ψ).Cover D ∧ η/4 ≤ ‖pointPair G F Ψ‖ :=
  (T.kernel_model hT hd).haar_test_mass F hF hη hm

#print axioms kernel_model
#print axioms haar_test
#print axioms haar_test_mass
end QuotChart

#print axioms KernelModel.compact_factor
#print axioms KernelModel.approximate
end Cyclic.Sharp.Transfer
