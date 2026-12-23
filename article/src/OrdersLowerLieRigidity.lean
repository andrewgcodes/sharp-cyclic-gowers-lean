import OrdersUnitsBCH
import OrdersCoordExpRat

/-! The rational leading bracket agrees with the mixed commutator
derivative on every coordinate pair. The ordered factorization and
integration of the identity on the Lie algebra then determine the
entire multiplication, independently of the filtration. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Lie
open Sharp.Vertical (unit_expansion)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G H : Model d)

lemma axis_line (i : Fin d) (t : ℝ) : t • axis i 1 = axis i t := by
  funext j
  by_cases h : j = i <;> simp [axis,h]

lemma comm_deriv (x : Vec d) (j : Fin d) :
    HasDerivAt (fun t => G.comm x (axis j t)) (G.adj x (axis j 1) - axis j 1) 0 := by
  let y := axis j 1
  have hd := (Jet.diff G.smooth_M 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((G.exp_ray_deriv (G.adj x y)).prodMk (G.exp_ray_deriv (-y))) (by simp; rfl)
  change HasDerivAt (fun t => G.mul (G.exp (t • G.adj x y)) (G.exp (t • -y)))
    (Jet.D G.M 0 (G.adj x y,-y)) 0 at hd
  rw [G.D_mul,← sub_eq_add_neg] at hd
  have he : (fun t => G.comm x (axis j t)) =
      (fun t : ℝ => G.mul (G.exp (t • G.adj x y)) (G.exp (t • -y))) := by
    funext t
    rw [← map_smul,smul_neg,G.exp_neg,G.adj_apply,G.exp_log]
    simp only [y,axis_line,G.exp_axis,Model.comm,G.inv_prod,G.assoc]
  rw [he]
  exact hd

theorem bracket_axes (i j k : Fin d) :
    extendC G.bracketQ (axis i 1) (axis j 1) k = G.bracket i j k := by
  have hd := (G.adj_deriv (axis i 1) (axis j 1)).sub_const (axis j 1)
  simp only [axis_line,G.exp_axis] at hd
  have he (s : ℝ) : deriv (fun t => G.comm (axis i s) (axis j t) k) 0 =
      (G.adj (axis i s) (axis j 1) - axis j 1) k :=
    (hasDerivAt_pi.mp (comm_deriv G (axis i s) j) k).deriv
  rw [Model.bracket]
  simp only [he]
  exact (hasDerivAt_pi.mp hd k).deriv.symm

variable {G H}
theorem same_bracket (hb : G.bracket = H.bracket) (x y : Vec d) :
    extendC G.bracketQ x y = extendC H.bracketQ x y := by
  have he (i j : Fin d) : extendC G.bracketQ (axis i 1) (axis j 1) =
      extendC H.bracketQ (axis i 1) (axis j 1) := by
    funext k
    rw [bracket_axes,bracket_axes,hb]
  rw [← unit_expansion x,← unit_expansion y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,he]

theorem same_logMul (hb : G.bracket = H.bracket) (x y : Vec d) :
    G.logMul x y = H.logMul x y :=
  G.map_logMul (W := ⊤) H LinearMap.id
    (fun a _ b _ => ⟨Submodule.mem_top,same_bracket hb a b⟩)
    (show x ∈ (⊤ : Submodule ℝ (Vec d)) from Submodule.mem_top)
    (show y ∈ (⊤ : Submodule ℝ (Vec d)) from Submodule.mem_top)

lemma log_mul (G : Model d) (x y : Vec d) :
    G.log (G.mul x y) = G.logMul (G.log x) (G.log y) := by
  rw [Model.logMul,G.exp_log,G.exp_log]

theorem same_log (hb : G.bracket = H.bracket) (x : Vec d) : G.log x = H.log x := by
  induction x using G.ordered_induction with
  | h0 => rw [G.log_zero,H.log_zero]
  | step x i ih =>
    have he := (G.cut_succ x i).symm.trans (H.cut_succ x i)
    rw [log_mul G,he,log_mul H,ih,G.log_axis,H.log_axis,same_logMul hb]

theorem same_mul (hb : G.bracket = H.bracket) : G.mul = H.mul := by
  funext x y
  apply H.log_injective
  rw [← same_log hb,log_mul,log_mul,same_logMul hb,same_log hb x,same_log hb y]

theorem model_ext (hs : G.step = H.step) (hw : G.w = H.w) (hb : G.bracket = H.bracket) :
    G = H := by
  have hm := same_mul hb
  cases G
  cases H
  cases hs
  cases hw
  cases hm
  rfl

#print axioms bracket_axes
#print axioms same_mul
#print axioms model_ext
end Cyclic.Orders.Nil.Lower.Lie
end
