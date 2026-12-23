import OrdersHaarDefs
import OrdersDenomHaar
import OrdersDescentMode

/-! Two ways of passing a test back to the previous function.
A quotient pulls an ideal back without increasing its codimension.
A Fourier projection acts on the test by the same projection. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module UnitAddTorus
open Sharp (Torus Z eps)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d e t n D k : ℕ} {G : Model d} {H : Model e} {δ : ℝ}

theorem Model.Strict.capture {π : G.Hom H} (hp : Strict π)
    {g : H.Readout} {f : G.Readout} (he : ∀ x, g (hp.induced x) = f x)
    (hh : H.Capture g D δ) : G.Capture f D δ := by
  obtain ⟨W,hw,hd,A,hA,hi,hp'⟩ := hh
  refine ⟨W.comap (π.logQ hp.cont),π.ideal_comap hp.cont hw,
    (codim_comap_le _ _).trans hd,A.comp ⟨_,hp.continuous_induced⟩,fun x => hA _,?_,?_⟩
  · intro x hx y
    change A (hp.induced (G.leftAction x y)) = A (hp.induced y)
    rw [hp.induced_action]
    exact hi _ ((π.mem_comap_iff hp.cont x).mp hx) _
  · have hf : ⇑f = ⇑g ∘ hp.induced := funext fun x => (he x).symm
    change δ ≤ ‖G.pairing f (⇑A ∘ hp.induced)‖
    rw [hf,hp.pairing_pull g A g.continuous.measurable A.continuous.measurable]
    exact hp'

theorem Central.capture (A : Central G t) (F : G.Readout) (χ : Z t)
    (h : G.Capture (A.mode F χ) D δ) : G.Capture F D δ := by
  apply h.transfer
  intro W _ B hB hi
  exact ⟨A.mode B χ,A.mode_bound B hB χ,A.mode_invariant B hi χ,A.mode_pairing F B χ⟩

def Model.TopPure (G : Model d) (F : G.Readout) : Prop :=
  ∀ x, G.level G.step x → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ y, F (G.leftAction x y) = c * F y

theorem Model.top_pure (G : Model d) (F : G.Readout) (χ : Z d) :
    G.TopPure (G.topAction.mode F χ) := by
  intro x hx
  exact ⟨mFourier χ (Sharp.Ext.torus x),Sharp.Vertical.mFourier_unit _ _,G.top_mode_level F χ hx⟩

theorem Model.purify (hk : 1 ≤ G.step) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hn : 2 ≤ n) (h : eps n ≤ ‖G.meanCube (G.step+1) F‖) :
    ∃ f : G.Readout, (∀ x, ‖f x‖ ≤ 1) ∧ G.TopPure f ∧
      eps (3*n) ≤ ‖G.meanCube (G.step+1) f‖ ∧
        ∀ {D : ℕ} {δ : ℝ}, G.Capture f D δ → G.Capture F D δ := by
  obtain ⟨χ,hχ⟩ := G.top_selection hk F hf hn h
  exact ⟨_,G.topAction.mode_bound F hf χ,G.top_pure F χ,hχ,G.topAction.capture F χ⟩

#print axioms Model.Strict.capture
#print axioms Model.purify
end Cyclic.Orders.Nil
end
