import SharpCoordExpChart

/-! A Trotter argument linearizes a continuous homomorphism. Scale
the logarithm of a product back from the n-th roots of its arguments.
Its limit is addition by the derivative of multiplication at zero. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Coord.Jet Filter
open scoped Topology
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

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
  simpa only [Function.comp_def,zero_add,hz,sub_zero,inv_inv] using
    (contracted_deriv G u v).tendsto_slope_zero.comp ht

namespace Filtered
variable (h : Filtered G J φ)
include h

theorem linearize (hc : Continuous φ) :
    ∃ L : Vec d →ₗ[ℝ] Vec e, ∀ x, J.log (φ x) = L (G.log x) := by
  let F : Vec d → Vec e := J.log ∘ φ ∘ G.exp
  have hF : Continuous F := J.smooth_log.continuous.comp (hc.comp G.smooth_exp.continuous)
  have hs (n : ℕ) (x : Vec d) : F ((n:ℝ) • x) = (n:ℝ) • F x := by
    simp only [F,Function.comp_apply,G.exp_nat,h.pow,J.log_pow]
  have hi (n : ℕ) (x : Vec d) : F ((n:ℝ)⁻¹ • x) = (n:ℝ)⁻¹ • F x := by
    by_cases hn : (n:ℝ) = 0
    · simp [hn,F,h.zero]
    rw [← smul_right_inj hn,← hs,smul_inv_smul₀ hn,smul_inv_smul₀ hn]
  have hmul (x y : Vec d) :
      F (G.log (G.mul x y)) = J.log (J.mul (φ x) (φ y)) := by
    simp only [F,Function.comp_apply,G.exp_log,h.mul]
  have hf (x : Vec d) : φ (G.exp x) = J.exp (F x) := (J.exp_log _).symm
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
  change J.log (φ x) = J.log (φ (G.exp (G.log x)))
  rw [G.exp_log]

theorem kernel_chart (hc : Continuous φ) :
    ∃ L : Vec d →ₗ[ℝ] Vec e, (∀ x, J.log (φ x) = L (G.log x)) ∧
      (∀ x, φ x = 0 ↔ G.log x ∈ L.ker) ∧
      G.exp '' (L.ker : Set (Vec d)) = {x | φ x = 0} := by
  obtain ⟨L,hL⟩ := h.linearize hc
  have he (x : Vec d) : φ x = 0 ↔ G.log x ∈ L.ker := by
    rw [LinearMap.mem_ker,← hL]
    exact ⟨fun h => by rw [h,J.log_zero],fun h => J.log_injective (h.trans J.log_zero.symm)⟩
  refine ⟨L,hL,he,?_⟩
  ext x
  rw [Set.mem_ofPred_eq,he]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [G.log_exp]
  exact fun hx => ⟨G.log x,hx,G.exp_log _⟩

theorem kernel_pathConnected (hc : Continuous φ) : IsPathConnected {x | φ x = 0} := by
  obtain ⟨L,_,_,he⟩ := h.kernel_chart hc
  rw [← he]
  exact (L.ker.convex.isPathConnected ⟨0,L.ker.zero_mem⟩).image G.smooth_exp.continuous

theorem kernel_connected (hc : Continuous φ) : IsConnected {x | φ x = 0} :=
  (h.kernel_pathConnected hc).isConnected

#print axioms linearize
#print axioms kernel_chart
#print axioms kernel_connected
end Filtered
end Cyclic.Sharp.Transfer
