import OrdersLayersDefs
import OrdersLayersLie
import OrdersBracketCost
import OrdersApexPrimeDefs
import OrdersCoordPrimeTest
import OrdersCoordLayerMap

/-! Pass the rational tensor budget to the actual quotient.
The continuous test can be replaced by a Lipschitz readout after
the quotient is chosen, with no effect on the budget. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open scoped Classical
set_option autoImplicit false
variable {d s B : ℕ} {G : Model d} {D : ℕ → ℕ} {η : ℝ} {F : G.Readout}

def Transfer.Source.Charged (T : Transfer.Source) (s b : ℕ) :=
  T.G.JointCost ⊥ b ∧ T.G.step = s-1 ∧ ∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F

theorem Model.CaptureExact.charged (h : G.CaptureExact F D B η)
    (hf : ∀ x, ‖F x‖ ≤ 1) (hη : 0 < η) (hs : G.step = s-1) :
    ∃ (Ψ : G.Readout) (T : Transfer.Source), T.Charged s B ∧
      (∀ x, ‖Ψ x‖ ≤ 1) ∧ η/2 ≤ ‖G.pairing F Ψ‖ ∧
      ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec d), G.Polynomial u →
        ∃ v : ZMod p → Vec T.d, T.G.Polynomial v ∧
          ∀ x, T.F (v x) = Ψ (G.project (u x)) := by
  obtain ⟨W,hW,_,hjoint,f,hf',hi,hcorr⟩ := h
  obtain ⟨e,H,hH,_,π,hπ,hker,g,hg⟩ := G.factor_readout W hW f hi
  have hmap : W ≤ Submodule.comap (π.logQ hπ.cont) ⊥ := by
    intro x hx
    rw [← realQ_mem_realSpace_iff]
    have ht := (π.mem_comap_iff (W := ⊥) hπ.cont (G.exp (realQ x))).mpr
    rw [G.log_exp] at ht
    exact ht (by rw [(hker _).mpr (by rw [G.log_exp]; exact Sharp.Vertical.realSpace_mem hx),
      H.log_zero]; exact Submodule.zero_mem _)
  have ht : H.JointCost ⊥ B := hjoint.descend _ (π.logQ_bracket hπ.cont) hπ.logQ_surjective hmap
  have hu (y : H.Space) : ‖g y‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hg]
    exact hf' x
  obtain ⟨A,hA,hL,happrox⟩ := H.approximate g hu (half_pos hη)
  let Ψ : G.Readout := ⟨fun x => A (hπ.induced x),A.continuous.comp hπ.continuous_induced⟩
  let T : Transfer.Source := ⟨e,H,fun x => A (H.project x)⟩
  have he (x : G.Space) : ‖f x - Ψ x‖ ≤ η/2 := by rw [← hg]; exact happrox _
  have hdiff := G.pairing_uniform F.continuous f.continuous Ψ.continuous hf he
  have htri := norm_le_norm_sub_add (G.pairing F f) (G.pairing F Ψ)
  refine ⟨Ψ,T,⟨ht,hH.trans hs,hL⟩,fun x => hA _,by linarith only [htri,hdiff,hcorr],?_⟩
  intro p _ u hpol
  exact ⟨π.toFun ∘ u,π.polynomial hpol,fun x => (congrArg A (hπ.induced_project (u x))).symm⟩

#print axioms Model.CaptureExact.charged
end Cyclic.Orders.Nil
end
