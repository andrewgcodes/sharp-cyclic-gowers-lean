import OrdersControlOperator
import OrdersCoordPairQuot
import OrdersDenomFactor
import OrdersHaarPull

/-! Pass the operator through the strict quotient by the side kernel.
All cube integrals and captured pairings have their exact transport
laws. The resulting second layer has bounded dimension. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
set_option autoImplicit false
open Module
open scoped ComplexConjugate

theorem operator_quotient {d R : ℕ} (G : Model d) (L : Submodule ℚ (VecQ (dim G)))
    (hL : (H G).ideal L) (a : Vec d) (Ψ : (H G).Readout)
    (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (hI : (H G).invariantBy L Ψ)
    (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) (hR : finrank ℚ (VecQ (dim G) ⧸ L) ≤ R) :
    ∃ (e : ℕ) (Q : Model e), Q.step = G.step ∧ finrank ℚ (Q.layerQ 2) ≤ R ∧
      (∃ K' : Submodule ℚ (VecQ e), Q.ideal K' ∧ finrank ℚ (VecQ e ⧸ K') ≤ R ∧
        ∀ x y, Q.log x ∈ realSpace K' → Q.level 2 y → Q.mul x y = Q.mul y x) ∧
      ∃ (g : G.Readout) (b : Q.Readout), (∀ x, ‖b x‖ ≤ 1) ∧
        (∀ k, G.meanCube k g = Q.meanCube k b) ∧
        (∀ D : G.Readout, G.pairing D g = (H G).pairing
          (fun z => D (fst G z) * conj (f (G.leftAction a (snd G z)))) Ψ) ∧
        ∀ {D : ℕ} {δ : ℝ}, Q.Capture b D δ → G.Capture f (D+R) δ := by
  obtain ⟨g,hg,hn,hpair,hcap⟩ := operator_capture G L hL a Ψ hΨ hI f hf hR
  obtain ⟨e,Q,hs,_,π,hπ,hker,b,he⟩ := G.factor_readout _ (N_ideal G L hL) g hn
  obtain ⟨hd,hK⟩ := quotient_bounds G L hL hR hπ hker
  refine ⟨e,Q,hs,hd,hK,g,b,?_,?_,hpair,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hπ.onto_induced x
    rw [he]
    exact hg y
  · intro k
    have hh : b ∘ hπ.induced = (g : G.Space → ℂ) := funext he
    rw [← hh,hπ.meanCube_pull _ _ b.continuous.measurable]
  intro D δ h
  exact hcap (hπ.capture he h)
#print axioms operator_quotient
end Cyclic.Orders.Nil.Pair
