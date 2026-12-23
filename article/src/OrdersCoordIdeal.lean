import OrdersCoordIdealLinear

/-! Rational ideals under intersection and inverse image. The
logarithmic differential of a continuous lattice homomorphism is
defined over the rationals. The codimension bounds precede any
construction of an ordered chart on the quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e m : ℕ}

lemma codim_inf_le (U V : Submodule ℚ (VecQ d)) :
    finrank ℚ (VecQ d ⧸ (U ⊓ V)) ≤ finrank ℚ (VecQ d ⧸ U) + finrank ℚ (VecQ d ⧸ V) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  have := (U ⊔ V).finrank_le
  have := U.finrank_quotient_add_finrank
  have := V.finrank_quotient_add_finrank
  have := (U ⊓ V).finrank_quotient_add_finrank
  omega

lemma codim_comap_le (f : VecQ d →ₗ[ℚ] VecQ e) (U : Submodule ℚ (VecQ e)) :
    finrank ℚ (VecQ d ⧸ U.comap f) ≤ finrank ℚ (VecQ e ⧸ U) := by
  have he : U.comap f = (U.mkQ.comp f).ker := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [he,(U.mkQ.comp f).quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le _

namespace Model
variable {G : Model d} {J : Model e}
  {U V : Submodule ℚ (VecQ d)} {W : Submodule ℚ (VecQ e)}

theorem ideal.inf (hu : G.ideal U) (hv : G.ideal V) : G.ideal (U ⊓ V) := by
  unfold ideal
  rw [realSpace_inf]
  intro x x' y y' hx hy
  exact ⟨hu _ _ _ _ hx.1 hy.1,hv _ _ _ _ hx.2 hy.2⟩

theorem ideal_bot (G : Model d) : G.ideal ⊥ := by
  unfold ideal
  rw [realSpace_bot]
  intro x x' y y' hx hy
  change x-x' = 0 at hx
  change y-y' = 0 at hy
  rw [sub_eq_zero.mp hx,sub_eq_zero.mp hy,sub_self]
  exact Submodule.zero_mem _

theorem ideal_top (G : Model d) : G.ideal ⊤ := by
  unfold ideal
  rw [realSpace_top]
  exact fun _ _ _ _ _ _ => Submodule.mem_top

theorem ideal.comap (h : J.ideal W) (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, extendQ f (G.logMul x y) = J.logMul (extendQ f x) (extendQ f y)) :
    G.ideal (W.comap f) := by
  unfold ideal
  rw [realSpace_comap]
  intro x x' y y' hx hy
  rw [Submodule.mem_comap,map_sub,hf,hf]
  rw [Submodule.mem_comap,map_sub] at hx hy
  exact h _ _ _ _ hx hy

namespace Hom
variable (π : G.Hom J) (hc : Continuous π.toFun)

def logQ (π : G.Hom J) (hc : Continuous π.toFun) : VecQ d →ₗ[ℚ] VecQ e :=
  Fintype.linearCombination ℚ (fun i j => (π.deriv_rational hc i j).choose)

theorem logQ_axis (i : Fin d) :
    realQ (π.logQ hc (Pi.single i 1)) = fderiv ℝ π.toFun 0 (axis i 1) := by
  funext j
  simp [logQ,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,ite_apply,
    Cyclic.Sharp.Vertical.realQ,← (π.deriv_rational hc i j).choose_spec]

theorem extend_logQ :
    extendQ (π.logQ hc) = (fderiv ℝ π.toFun 0).toLinearMap := by
  apply LinearMap.ext
  intro x
  rw [← unit_expansion x]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← realQ_unit,extendQ_apply,logQ_axis,realQ_unit]
  rfl

lemma logQ_map (x : Vec d) :
    extendQ (π.logQ hc) (G.log x) = J.log (π.toFun x) := by
  rw [extend_logQ,π.log_map hc]
  rfl

lemma logQ_logMul (x y : Vec d) :
    extendQ (π.logQ hc) (G.logMul x y) =
      J.logMul (extendQ (π.logQ hc) x) (extendQ (π.logQ hc) y) := by
  rw [logMul,π.logQ_map hc,π.mul,J.log_mul,← π.logQ_map hc,← π.logQ_map hc,G.log_exp,G.log_exp]

theorem ideal_comap (h : J.ideal W) : G.ideal (W.comap (π.logQ hc)) :=
  h.comap _ (π.logQ_logMul hc)

theorem mem_comap_iff (x : Vec d) :
    G.log x ∈ realSpace (W.comap (π.logQ hc)) ↔ J.log (π.toFun x) ∈ realSpace W := by
  rw [realSpace_comap,Submodule.mem_comap,π.logQ_map hc]

theorem kernel_ideal : G.ideal (π.logQ hc).ker := by
  simpa only [Submodule.comap_bot] using π.ideal_comap hc J.ideal_bot

theorem kernel_iff (x : Vec d) :
    π.toFun x = 0 ↔ G.log x ∈ realSpace (π.logQ hc).ker := by
  rw [realSpace_ker,extend_logQ,π.kernel_log_iff hc]

theorem kernel_codim : finrank ℚ (VecQ d ⧸ (π.logQ hc).ker) ≤ e := by
  rw [(π.logQ hc).quotKerEquivRange.finrank_eq]
  exact (π.logQ hc).range.finrank_le.trans_eq (by simp [Cyclic.Sharp.VecQ])

end Hom
end Model

#print axioms Model.ideal_iff_normal
#print axioms Model.ideal.inf
#print axioms Model.Hom.extend_logQ
#print axioms Model.Hom.kernel_ideal
#print axioms Model.Hom.kernel_iff
#print axioms Model.Hom.kernel_codim
end Cyclic.Orders.Nil
