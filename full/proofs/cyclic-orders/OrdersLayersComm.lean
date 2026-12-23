import OrdersLayersLie
import OrdersDenomFactor
import OrdersShortBCH

/-! Vanishing of a rational bracket modulo an ideal forces pointwise
commutation modulo that ideal. At each stage the commutator is central
after quotient by the next layer, so its logarithm is the bracket. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Sharp.Vertical Module
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {H : Model e} {U W : Submodule ℚ (VecQ d)}

theorem Hom.map_extendC_log (π : G.Hom H) (hc : Continuous π.toFun) (x y : Vec d) :
    extendQ (π.logQ hc) (extendC G.bracketQ (G.log x) (G.log y)) =
      extendC H.bracketQ (H.log (π.toFun x)) (H.log (π.toFun y)) := by
  rw [map_extendC _ (π.logQ_logMul hc),π.logQ_map,π.logQ_map]

lemma comm_zero_of_bracket (G : Model d) (x y : Vec d)
    (hb : extendC G.bracketQ (G.log x) (G.log y) = 0) : G.comm x y = 0 := by
  have step (i : ℕ) (hi : G.level i (G.comm x y)) : G.level (i+1) (G.comm x y) := by
    obtain ⟨e,H,_,_,π,hπ,hker⟩ := G.factor _ (G.layerQ_ideal (i+1))
    simp only [G.log_mem_layerQ] at hker
    rw [← hker,π.comm]
    have hc (z : Vec e) : H.mul z (H.comm (π.toFun x) (π.toFun y)) =
        H.mul (H.comm (π.toFun x) (π.toFun y)) z := by
      obtain ⟨w,_,rfl⟩ := hπ.onto 1 z (H.level_one _)
      have hz := (hker _).mpr (G.level_comm hi (G.level_one w))
      rw [π.comm,π.comm,comm] at hz
      exact ((H.inv_mul_cancel_right _ _).symm.trans
        ((congrArg (fun a => H.mul a _) hz).trans (H.zero_mul _))).symm
    have he := π.map_extendC_log hπ.cont x y
    rw [hb,map_zero] at he
    apply H.log_injective
    rw [H.log_zero,he]
    symm
    apply H.central_bracket
    · intro w
      rw [H.exp_log]
      exact hc w
    rw [H.exp_log,H.exp_log]
  have hall (i : ℕ) : G.level i (G.comm x y) := by
    induction i with
    | zero => exact G.level_mono (by omega) (G.level_one _)
    | succ i ih => exact step i ih
  exact G.level_end (hall _)

theorem ideal.comm_of_bracket (hW : G.ideal W) (x y : Vec d)
    (hb : extendC G.bracketQ (G.log x) (G.log y) ∈ realSpace W) :
    G.log (G.comm x y) ∈ realSpace W := by
  obtain ⟨e,H,_,_,π,hπ,hker⟩ := G.factor _ hW
  rw [← hker,π.comm]
  apply H.comm_zero_of_bracket
  rw [← π.map_extendC_log hπ.cont,← LinearMap.mem_ker,← realSpace_ker,
    π.ker_logQ_eq hπ.cont hker]
  exact hb

theorem ideal.comm_into_of_bracketQ (hW : G.ideal W)
    (hb : ∀ x ∈ U, ∀ y, G.bracketQ x y ∈ W) :
    ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace W := by
  intro x y hx
  apply hW.comm_of_bracket
  have he : realSpace U ≤ (realSpace W).comap ((extendC G.bracketQ).flip (G.log y)) := by
    apply realSpace_le
    intro z hz
    change extendC G.bracketQ (realQ z) (G.log y) ∈ realSpace W
    have hy : realSpace (⊤ : Submodule ℚ (VecQ d)) ≤
        (realSpace W).comap (extendC G.bracketQ (realQ z)) := by
      apply realSpace_le
      intro w _
      rw [Submodule.mem_comap,extendC_apply]
      exact realSpace_mem (hb z hz w)
    rw [realSpace_top] at hy
    exact hy Submodule.mem_top
  exact he hx

theorem Central.bracketQ_zero (h : G.Central W) (x : VecQ d) (hx : x ∈ W) (y : VecQ d) :
    G.bracketQ x y = 0 := by
  apply BCH.rat_injective
  rw [realQ_zero,← extendC_apply]
  apply G.central_bracket
  · intro w
    simp
  rw [comm,h _ _ (realSpace_mem hx),G.mul_inv,G.log_zero]

#print axioms comm_zero_of_bracket
#print axioms ideal.comm_into_of_bracketQ
#print axioms Central.bracketQ_zero
end Cyclic.Orders.Nil.Model
end
