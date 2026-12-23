import SharpDenomLieBoundComm

/-! Compute the mixed derivative directly from the two addition
identities. This determines the sign and the factor of one half
without a choice of exponential chart. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Vertical
open scoped Classical BigOperators commutatorElement
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

namespace LieBound

theorem axis_deriv (f p : ℝ → ℝ) (hc : Continuous f)
    (h : ∀ s t, f (s+t) = f s + f t + s * p t) : deriv f 0 = f 1 - p 1 / 2 := by
  have hp (t : ℝ) : p t = t * p 1 := by
    have h₁ := h 1 t
    rw [add_comm 1 t,h t 1] at h₁
    linarith only [h₁]
  let g := fun s : ℝ => f s - s*s*(p 1/2)
  have hg (s t : ℝ) : g (s+t) = g s + g t := by
    unfold g
    rw [h,hp t]
    ring
  have hlin (s : ℝ) : g s = s * g 1 := by
    let L : ℝ →+ ℝ := AddMonoidHom.mk' g hg
    have hL : Continuous L := hc.sub ((continuous_id.mul continuous_id).mul continuous_const)
    simpa only [smul_eq_mul,mul_one] using! map_real_smul L hL s 1
  have he : f = fun t : ℝ => t*g 1 + t*t*(p 1/2) := by
    funext t
    exact (sub_eq_iff_eq_add.mp (hlin t))
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (g 1)).add
    (((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul_const (p 1/2))
  conv_lhs => rw [he]
  refine hd.deriv.trans ?_
  simp [g]

lemma axis_cont (i : Fin d) : Continuous (axis i) := by
  have h : axis i = fun t : ℝ => t • axis i 1 := funext (axis_scale i)
  rw [h]
  fun_prop

lemma comm_deriv₁ (i : Fin d) (y : Vec d) (L : Vec d →ₗ[ℝ] ℝ) :
    deriv (fun t : ℝ => L (G.comm (axis i t) y)) 0 =
      L (G.comm (axis i 1) y) - L (lieCoord G (axis i 1) (G.comm (axis i 1) y)) / 2 := by
  apply axis_deriv _ (fun t => L (lieCoord G (axis i 1) (G.comm (axis i t) y)))
  · exact L.continuous_of_finiteDimensional.comp
      ((comm_cont G).comp ((axis_cont i).prodMk continuous_const))
  intro s t
  rw [← G.mul_axis,comm_left,map_add,map_add]
  have he : lieCoord G (axis i s) = s • lieCoord G (axis i 1) := by
    rw [axis_scale i s,map_smul]
  rw [he,LinearMap.smul_apply,map_smul,smul_eq_mul]

lemma comm_deriv₂ (x : Vec d) (j k : Fin d) :
    deriv (fun u : ℝ => G.comm x (axis j u) k) 0 =
      G.comm x (axis j 1) k - lieCoord G (axis j 1) (G.comm x (axis j 1)) k / 2 := by
  apply axis_deriv _ (fun u => lieCoord G (axis j 1) (G.comm x (axis j u)) k)
  · exact (continuous_apply k).comp
      ((comm_cont G).comp (continuous_const.prodMk (axis_cont j)))
  intro s t
  rw [← G.mul_axis,comm_right,Pi.add_apply,Pi.add_apply]
  have he : lieCoord G (axis j s) = s • lieCoord G (axis j 1) := by
    rw [axis_scale j s,map_smul]
  rw [he,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]

lemma mixed (i j k : Fin d) :
    let x := axis i 1
    let y := axis j 1
    let c := G.comm x y
    G.bracket i j k = c k - lieCoord G y c k / 2 - lieCoord G x c k / 2 := by
  let L : Vec d →ₗ[ℝ] ℝ :=
    LinearMap.proj k - (2:ℝ)⁻¹ • ((LinearMap.proj k).comp (lieCoord G (axis j 1)))
  have hl (v : Vec d) : L v = v k - lieCoord G (axis j 1) v k / 2 := by
    simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      LinearMap.comp_apply,smul_eq_mul,div_eq_inv_mul]
  have hd := comm_deriv₁ G i (axis j 1) L
  simp only [hl,fourth,Pi.zero_apply,zero_div,sub_zero] at hd
  simp only [Model.bracket,comm_deriv₂]
  exact hd

theorem group_of_lie (i j : Fin d) :
    let x := axis i 1
    let y := axis j 1
    let z := lieCoord G x y
    G.comm x y = z + (2:ℝ)⁻¹ • lieCoord G x z + (2:ℝ)⁻¹ • lieCoord G y z := by
  let x := axis i 1
  let y := axis j 1
  let c := G.comm x y
  have he : lieCoord G x y =
      c - (2:ℝ)⁻¹ • lieCoord G y c - (2:ℝ)⁻¹ • lieCoord G x c := by
    funext k
    simpa only [x,y,c,lieCoord_axis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
      using (mixed G i j k)
  have hl (w : Vec d) : lieCoord G w (lieCoord G x y) = lieCoord G w c := by
    rw [he,map_sub,map_sub,map_smul,map_smul]
    simp only [c,fourth,smul_zero,sub_zero]
  change c = lieCoord G x y + (2:ℝ)⁻¹ • lieCoord G x (lieCoord G x y) +
    (2:ℝ)⁻¹ • lieCoord G y (lieCoord G x y)
  rw [hl,hl,he]
  abel

#print axioms axis_deriv
#print axioms mixed
#print axioms group_of_lie
end LieBound
end Cyclic.Sharp.Obstruction
end
