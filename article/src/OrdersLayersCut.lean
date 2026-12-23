import OrdersLayersComm
import OrdersLayersRecord
import OrdersHaarCenter
import OrdersCoordCutPromotion

/-! Once the recorded forms exhaust the annihilator of the last
layer, only a single scalar condition per missing direction is needed.
The cross term has linear cost even for a large second layer. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module Sharp.Vertical
open Sharp (Z)
set_option autoImplicit false
variable {d k r R : ℕ} {G : Model d} {U V N : Submodule ℚ (VecQ d)}

theorem Model.top_layer_central (G : Model d) (hs : G.step = k) :
    G.Central (G.layerQ k) := by
  intro x y hy
  have hz : G.level G.step (G.exp y) := (G.exp_level _ _).mpr
    (by rw [hs]; exact (G.mem_layerQ _ _).mp hy)
  have h : G.mul (G.topPart (G.exp y)) x = G.mul x (G.topPart (G.exp y)) :=
    G.topLift.commute (G.exp y) x
  rw [G.topPart_fixed hz] at h
  exact h.symm

theorem Frame.cross_cut (A : Frame G N r) (χ : Z r)
    (hu : ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N)
    (hv : V ≤ U) (hc : G.CommInto V U (A.ker χ)) :
    ∃ J : Submodule ℚ (VecQ d),
      finrank ℚ (VecQ d ⧸ J) ≤ finrank ℚ (VecQ d ⧸ V) + finrank ℚ (VecQ d ⧸ U) ∧
      ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace (A.ker χ) := by
  obtain ⟨P,hP⟩ := U.exists_isCompl
  let b : VecQ d →ₗ[ℚ] Dual ℚ P := P.dualRestrict.comp (G.bracketQ.compr₂ (A.β χ))
  have hdim : finrank ℚ (VecQ d ⧸ b.ker) ≤ finrank ℚ (VecQ d ⧸ U) := by
    rw [b.quotKerEquivRange.finrank_eq,(U.quotientEquivOfIsCompl P hP).finrank_eq]
    refine b.range.finrank_le.trans_eq ?_
    change finrank ℚ (P →ₗ[ℚ] ℚ) = _
    rw [finrank_linearMap,finrank_self,mul_one]
  refine ⟨V ⊓ b.ker,(codim_inf_le _ _).trans (Nat.add_le_add_left hdim _),
    (A.ker_ideal χ).comm_into_of_bracketQ ?_⟩
  intro x hx y
  have hy : y ∈ U ⊔ P := by rw [hP.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu',p,hp,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  refine (A.ker χ).add_mem (hc.bracketQ (A.ker_ideal χ) hx.1 hu') ?_
  rw [A.mem_ker]
  refine ⟨G.bracket_mem A.central hu (hv hx.1) p,?_⟩
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx.2) ⟨p,hp⟩

theorem Model.Recorded.comm_top (hs : G.step = k) (h : G.Recorded (G.layerQ k) R)
    (hc : G.CentralizesSecond U) :
    ∃ T : Submodule ℚ (VecQ d),
      finrank ℚ (VecQ d ⧸ T) ≤ finrank ℚ (VecQ d ⧸ U) + R ∧ G.CentralizesSecond T ∧
      ∀ x y, G.log x ∈ realSpace T → G.log (G.comm x y) ∈ realSpace (G.layerQ k) := by
  obtain ⟨V,hv,he⟩ := h.radical
  refine ⟨U ⊓ V,(codim_inf_le _ _).trans (Nat.add_le_add_left hv _),
    hc.restrict inf_le_left,(G.top_layer_central hs).ideal.comm_into_of_bracketQ ?_⟩
  exact fun x hx => he x hx.2

#print axioms Frame.cross_cut
#print axioms Model.Recorded.comm_top
end Cyclic.Orders.Nil
end
