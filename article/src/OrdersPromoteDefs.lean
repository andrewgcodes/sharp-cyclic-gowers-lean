import OrdersBracketDefs
import OrdersDenomHaar
import OrdersCoordLayerMap
import SharpDefs

/-! Sharp promotion, with a common kernel for all the scalar certificates. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open Module
open scoped Classical
set_option autoImplicit false
variable {d e j k B : ℕ}

namespace Model
variable (G : Model d)

def faceSpace (j B : ℕ) : Submodule ℚ (VecQ d) :=
  G.layerQ (j-1) ⊓ sInf {W | ∃ b : VecQ d →ₗ[ℚ] ℚ,
    W = b.ker ∧ G.layerQ j ≤ b.ker ∧ G.ScalarCost b B}

theorem faceSpace_le (j B : ℕ) : G.faceSpace j B ≤ G.layerQ (j-1) := inf_le_left

theorem le_faceSpace (j B : ℕ) : G.layerQ j ≤ G.faceSpace j B := by
  apply le_inf (G.layerQ_antitone (by omega))
  apply le_sInf
  rintro W ⟨b,rfl,h,_⟩
  exact h

theorem mem_faceSpace (j B : ℕ) (x : VecQ d) :
    x ∈ G.faceSpace j B ↔ x ∈ G.layerQ (j-1) ∧
      ∀ b : VecQ d →ₗ[ℚ] ℚ, G.layerQ j ≤ b.ker → G.ScalarCost b B → b x = 0 := by
  rw [faceSpace,Submodule.mem_inf,Submodule.mem_sInf]
  refine and_congr_right fun _ => ⟨fun h b hb hc => h _ ⟨b,rfl,hb,hc⟩,?_⟩
  rintro h W ⟨b,rfl,hb,hc⟩
  exact h b hb hc

theorem Hom.layers_le {G : Model d} {H : Model e} (π : G.Hom H) (hc : Continuous π.toFun)
    (i : ℕ) : (G.layerQ i).map (π.logQ hc) ≤ H.layerQ i := by
  rintro _ ⟨x,hx,rfl⟩
  have he := π.logQ_map hc (G.exp (realQ x))
  rw [G.log_exp,Sharp.Vertical.extendQ_apply] at he
  rw [← realQ_mem_realSpace_iff,he,H.log_mem_layerQ]
  exact π.level i _ ((G.exp_level _ i).mpr ((G.mem_layerQ _ _).mp
    ((realQ_mem_realSpace_iff _ _).mpr hx)))

end Model

def FaceLower (j n B : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Model d), G.step = j-1 → ∀ f : G.Readout, (∀ x, ‖f x‖ ≤ 1) →
    eps n ≤ ‖G.meanCube j f‖ →
      ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧ G.JointCost W B ∧
        ∃ A : G.Readout, G.invariantBy W A ∧ G.pairing f A ≠ 0

def PromoteAt (k j n B : ℕ) {d : ℕ} (G : Model d) (f : G.Readout) : Prop :=
  ∃ (e : ℕ) (H : Model e), H.step = k ∧
    ∃ (π : G.Hom H) (hc : Continuous π.toFun), Function.Surjective π.toFun ∧
      (∀ x, integral x → ∃ y, integral y ∧ π.toFun y = x) ∧
      (π.logQ hc).ker ≤ G.faceSpace j B ∧
      (G.faceSpace j B).map (π.logQ hc) = H.layerQ j ∧
      (∀ i, i < j → (G.layerQ i).map (π.logQ hc) = H.layerQ i) ∧
      ∃ g : H.Readout, (∀ x, ‖g x‖ ≤ 1) ∧ eps (2*n) ≤ ‖H.meanCube (k+1) g‖ ∧
        ∀ A : H.Readout, H.pairing g A = G.pairing f (A ∘ π.induced)

def SharpPromote (k R : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ ∀ {j n B d : ℕ}, 3 ≤ j → j ≤ k → 2 ≤ n → FaceLower j (a*n) B →
    ∀ G : Model d, G.step = k → finrank ℚ (G.layerQ 2) ≤ R*n^(k-2) →
      ∀ f : G.Readout, (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖G.meanCube (k+1) f‖ → PromoteAt k j n B G f

#print axioms Model.Hom.layers_le
end Cyclic.Orders.Nil
end
