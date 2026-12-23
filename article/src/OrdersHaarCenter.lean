import OrdersHaarPull
import OrdersDenomFactor
import OrdersDenomFrame
import OrdersCoordLayerMap

/-! Push directions whose commutators vanish modulo the kernel
of a selected mode to genuine central directions on the quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open Module
set_option autoImplicit false
variable {d e a n D : ℕ} {G : Model d} {H : Model e}
  {W J : Submodule ℚ (VecQ d)}

theorem Model.Strict.central_image {π : G.Hom H} (hπ : Strict π)
    (hker : ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace W)
    (hc : ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace W) :
    H.Central (J.map (π.logQ hπ.cont)) := by
  intro y u hu
  obtain ⟨x,hx,hx'⟩ := (π.log_mem_map hπ.cont J (H.exp u)).mp (by rw [H.log_exp]; exact hu)
  obtain ⟨z,_,rfl⟩ := hπ.onto 1 y (H.level_one _)
  have hh := (hker _).mpr (hc x z hx)
  rw [Model.comm,π.mul,π.inv,π.mul,π.mul,hx'] at hh
  have he := congrArg (fun w => H.mul w (H.mul (π.toFun z) (H.exp u))) hh
  simpa only [H.assoc,H.inv_mul,H.mul_zero,H.zero_mul] using he.symm

def Model.NearCenter (G : Model d) (D : ℕ) :=
  ∃ V : Submodule ℚ (VecQ d), G.Central V ∧ finrank ℚ (VecQ d ⧸ V) ≤ D

theorem Model.central_quotient (hW : G.ideal W)
    (hc : ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace W)
    (hd : finrank ℚ (VecQ d ⧸ J) ≤ D)
    (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) (hi : G.invariantBy W f)
    (hh : eps n ≤ ‖G.meanCube a f‖) :
    ∃ (e : ℕ) (Q : Model e), Q.step = G.step ∧ Q.NearCenter D ∧
      ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ eps n ≤ ‖Q.meanCube a b‖ ∧
        ∀ {B : ℕ} {η : ℝ}, Q.Capture b B η → G.Capture f B η := by
  obtain ⟨e,Q,hs,_,π,hπ,hker,b,he⟩ := G.factor_readout W hW f hi
  refine ⟨e,Q,hs,⟨_,hπ.central_image hker hc,(hπ.codim_map_le _).trans hd⟩,
    b,?_,?_,fun hc' => hπ.capture he hc'⟩
  · intro y
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [he]
    exact hf _
  · rw [← hπ.meanCube_pull _ _ b.continuous.measurable,
      show b ∘ hπ.induced = (f : G.Space → ℂ) from funext he]
    exact hh

#print axioms Model.central_quotient
end Cyclic.Orders.Nil
end
