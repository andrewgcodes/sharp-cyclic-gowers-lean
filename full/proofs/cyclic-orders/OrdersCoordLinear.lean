import OrdersCoordExp

/-! A Trotter argument linearizes a continuous homomorphism. Scale
the logarithm of a product back from the n-th roots of its arguments.
Its limit is addition by the derivative of multiplication at zero. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Jet Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

lemma exp_ray_deriv (G : Model d) (u : Vec d) :
    HasDerivAt (fun t : ℝ => G.exp (t • u)) u 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
  exact G.exp_deriv.comp_hasDerivAt_of_eq 0 hd (by simp)

def contracted (G : Model d) (u v : Vec d) (t : ℝ) : Vec d :=
  G.log (G.mul (G.exp (t • u)) (G.exp (t • v)))

lemma contracted_deriv (G : Model d) (u v : Vec d) :
    HasDerivAt (contracted G u v) (u+v) 0 := by
  have hm := (Jet.diff G.smooth_M 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((exp_ray_deriv G u).prodMk (exp_ray_deriv G v)) (by simp; rfl)
  change HasDerivAt _ (D G.M 0 (u,v)) 0 at hm
  rw [G.D_mul] at hm
  exact G.log_deriv.comp_hasDerivAt_of_eq 0 hm (by simp)

theorem contracted_limit (G : Model d) (u v : Vec d) :
    Tendsto (fun n : ℕ => (n:ℝ) • contracted G u v (n:ℝ)⁻¹) atTop (𝓝 (u+v)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE _)
  have hz : contracted G u v 0 = 0 := by simp [contracted]
  simpa only [Function.comp_def,zero_add,hz,sub_zero, _root_.inv_inv] using
    (contracted_deriv G u v).tendsto_slope_zero.comp ht

namespace Hom
variable (h : G.Hom J)

theorem linearize (hc : Continuous h.toFun) :
    ∃ L : Vec d →ₗ[ℝ] Vec e, ∀ x, J.log (h.toFun x) = L (G.log x) := by
  let F : Vec d → Vec e := J.log ∘ h.toFun ∘ G.exp
  have hF : Continuous F := J.smooth_log.continuous.comp (hc.comp G.smooth_exp.continuous)
  have hs (n : ℕ) (x : Vec d) : F ((n:ℝ) • x) = (n:ℝ) • F x := by
    simp only [F,Function.comp_apply,G.exp_nat,h.pow,J.log_pow]
  have hi (n : ℕ) (x : Vec d) : F ((n:ℝ)⁻¹ • x) = (n:ℝ)⁻¹ • F x := by
    by_cases hn : (n:ℝ) = 0
    · simp [hn,F,h.zero]
    rw [← smul_right_inj hn,← hs,smul_inv_smul₀ hn,smul_inv_smul₀ hn]
  have hmul (x y : Vec d) :
      F (G.log (G.mul x y)) = J.log (J.mul (h.toFun x) (h.toFun y)) := by
    simp only [F,Function.comp_apply,G.exp_log,h.mul]
  have hf (x : Vec d) : h.toFun (G.exp x) = J.exp (F x) := (J.exp_log _).symm
  have ha (x y : Vec d) : F (x+y) = F x + F y := by
    have he (n : ℕ) :
        F ((n:ℝ) • contracted G x y (n:ℝ)⁻¹) =
        (n:ℝ) • contracted J (F x) (F y) (n:ℝ)⁻¹ := by
      simp only [hs,contracted,hmul,hf,hi]
    have ht := (hF.tendsto (x+y)).comp (contracted_limit G x y)
    simp only [Function.comp_def,he] at ht
    exact tendsto_nhds_unique ht (contracted_limit J (F x) (F y))
  let A := AddMonoidHom.mk' F ha
  refine ⟨(A.toRealLinearMap hF).toLinearMap,?_⟩
  intro x
  change J.log (h.toFun x) = J.log (h.toFun (G.exp (G.log x)))
  rw [G.exp_log]

theorem kernel_chart (hc : Continuous h.toFun) :
    ∃ L : Vec d →ₗ[ℝ] Vec e, (∀ x, J.log (h.toFun x) = L (G.log x)) ∧
      (∀ x, h.toFun x = 0 ↔ G.log x ∈ L.ker) ∧
      G.exp '' (L.ker : Set (Vec d)) = {x | h.toFun x = 0} := by
  obtain ⟨L,hL⟩ := h.linearize hc
  have he (x : Vec d) : h.toFun x = 0 ↔ G.log x ∈ L.ker := by
    rw [LinearMap.mem_ker,← hL]
    exact ⟨fun h => by rw [h,J.log_zero],fun h => J.log_injective (h.trans J.log_zero.symm)⟩
  refine ⟨L,hL,he,?_⟩
  ext x
  rw [Set.mem_ofPred_eq,he]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [G.log_exp]
  exact fun hx => ⟨G.log x,hx,G.exp_log _⟩

theorem kernel_pathConnected (hc : Continuous h.toFun) : IsPathConnected {x | h.toFun x = 0} := by
  obtain ⟨L,_,_,he⟩ := h.kernel_chart hc
  rw [← he]
  exact (L.ker.convex.isPathConnected ⟨0,L.ker.zero_mem⟩).image G.smooth_exp.continuous

theorem kernel_connected (hc : Continuous h.toFun) : IsConnected {x | h.toFun x = 0} :=
  (h.kernel_pathConnected hc).isConnected

theorem linearize_deriv (hc : Continuous h.toFun) :
    ∃ L : Vec d →L[ℝ] Vec e, (∀ x, J.log (h.toFun x) = L (G.log x)) ∧
      HasFDerivAt h.toFun L 0 ∧ ContDiff ℝ ∞ h.toFun := by
  obtain ⟨L,hL⟩ := h.linearize hc
  let A : Vec d →L[ℝ] Vec e := ⟨L,L.continuous_of_finiteDimensional⟩
  have he : h.toFun = J.exp ∘ A ∘ G.log := by
    funext x
    exact (J.exp_log _).symm.trans (congrArg J.exp (hL x))
  refine ⟨A,hL,?_,?_⟩
  · have ha : HasFDerivAt (A ∘ G.log) A 0 := (A.hasFDerivAt).comp 0 G.log_deriv
    have hj : HasFDerivAt J.exp (ContinuousLinearMap.id ℝ _) ((A ∘ G.log) 0) := by
      simpa using J.exp_deriv
    rw [he]
    exact hj.comp 0 ha
  · rw [he]
    exact J.smooth_exp.comp (A.contDiff.comp G.smooth_log)

theorem log_map (hc : Continuous h.toFun) (x : Vec d) :
    J.log (h.toFun x) = fderiv ℝ h.toFun 0 (G.log x) := by
  obtain ⟨L,hL,hd,_⟩ := h.linearize_deriv hc
  rw [hd.fderiv,hL]

theorem exp_map (hc : Continuous h.toFun) (x : Vec d) :
    h.toFun (G.exp x) = J.exp (fderiv ℝ h.toFun 0 x) := by
  apply J.log_injective
  rw [h.log_map hc,G.log_exp,J.log_exp]

theorem kernel_log_iff (hc : Continuous h.toFun) (x : Vec d) :
    h.toFun x = 0 ↔ G.log x ∈ (fderiv ℝ h.toFun 0).ker := by
  change h.toFun x = 0 ↔ fderiv ℝ h.toFun 0 (G.log x) = 0
  rw [← h.log_map hc]
  exact ⟨fun h => by rw [h,J.log_zero],fun h => J.log_injective (h.trans J.log_zero.symm)⟩

theorem kernel_subspace (hc : Continuous h.toFun) :
    ∃ W : Submodule ℝ (Vec d), Module.finrank ℝ (Vec d ⧸ W) ≤ e ∧
      (∀ x, h.toFun x = 0 ↔ G.log x ∈ W) ∧
      G.exp '' (W : Set (Vec d)) = {x | h.toFun x = 0} := by
  obtain ⟨L,_,hk,he⟩ := h.kernel_chart hc
  refine ⟨L.ker,?_,hk,he⟩
  rw [L.quotKerEquivRange.finrank_eq]
  exact L.range.finrank_le.trans_eq (by simp [Vec])

#print axioms linearize
#print axioms linearize_deriv
#print axioms exp_map
#print axioms kernel_connected
#print axioms kernel_subspace
end Hom
end Cyclic.Orders.Nil.Model
