import SharpDenomVerticalRational
import CoordBracket

/-! Identification of the restrictions with the genuine Lie bracket.
The kernel relevant for a top frequency is defined on the Lie algebra,
without a choice of components of the kernel on the quotient torus. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


open scoped Manifold ContDiff

local instance : LieGroup 𝓘(ℝ,Vec d) (minSmoothness ℝ 3) G.Point := by
  rw [minSmoothness_of_isRCLikeNormedField]
  infer_instance

def lieMapG : G.Algebra →ₗ[ℝ] G.Algebra →ₗ[ℝ] G.Algebra :=
  LinearMap.mk₂ ℝ (fun x y : G.Algebra => ⁅x,y⁆)
    (fun x y z => add_lie x y z) (fun c x y => smul_lie c x y)
    (fun x y z => lie_add x y z) (fun c x y => lie_smul c x y)

def lieCoord : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Vec d := lieMapG G

theorem lieCoord_axis (i j k : Fin d) :
    lieCoord G (axis i 1) (axis j 1) k = G.bracket i j k := by
  rw [G.bracket_eq_lie,G.basis_eq,G.basis_eq]
  rfl

theorem lift_axis (k : ℕ) (i : Fin (count G k)) (t : ℝ) :
    lift G k (axis i t) = axis (place G k i).val t := by
  funext j
  by_cases he : G.w j = k
  · let j' := (place G k).symm ⟨j,he⟩
    have hj : (place G k j').val = j := by simp only [j',Equiv.apply_symm_apply]
    rw [← hj,lift_at]
    have hiff : (place G k j').val = (place G k i).val ↔ j' = i :=
      ⟨fun h => (place G k).injective (Subtype.ext h),fun h => by rw [h]⟩
    simp only [axis,hiff]
  · have h : j ≠ (place G k i).val := fun h => he (h.symm ▸ (place G k i).property)
    rw [lift_off G _ he,axis,if_neg h]

theorem axis_scale {r : ℕ} (i : Fin r) (t : ℝ) : axis i t = t • axis i 1 := by
  ext j
  simp [axis,mul_ite]

theorem mixed_linear (c : ℝ) :
    deriv (fun t : ℝ => deriv (fun u : ℝ => t * (u*c)) 0) 0 = c := by
  have h (t : ℝ) : deriv (fun u : ℝ => t * (u*c)) 0 = t*c := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_mul t).deriv
  simp only [h]
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const c).deriv

theorem axis_lie_of_comm (a b c : ℕ)
    (L : Vec (count G a) →ₗ[ℝ] Vec (count G b) →ₗ[ℝ] Vec (count G c))
    (h : ∀ x y, part G c (G.comm (lift G a x) (lift G b y)) = L x y)
    (i : Fin (count G a)) (j : Fin (count G b)) (k : Fin (count G c)) :
    G.bracket (place G a i).val (place G b j).val (place G c k).val =
      L (axis i 1) (axis j 1) k := by
  have he (t u : ℝ) :
      G.comm (axis (place G a i).val t) (axis (place G b j).val u) (place G c k).val =
        t * (u * L (axis i 1) (axis j 1) k) := by
    rw [← lift_axis,← lift_axis,← part_apply G c (G.comm _ _) k,h,axis_scale i t,axis_scale j u,
      map_smul L,LinearMap.smul_apply,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [Model.bracket,he,mixed_linear]

theorem lie_of_comm (a b c : ℕ)
    (L : Vec (count G a) →ₗ[ℝ] Vec (count G b) →ₗ[ℝ] Vec (count G c))
    (h : ∀ x y, part G c (G.comm (lift G a x) (lift G b y)) = L x y)
    (x : Vec (count G a)) (y : Vec (count G b)) :
    part G c (lieCoord G (lift G a x) (lift G b y)) = L x y := by
  have H (i : Fin (count G a)) (j : Fin (count G b)) :
      part G c (lieCoord G (lift G a (axis i 1)) (lift G b (axis j 1))) =
        L (axis i 1) (axis j 1) := by
    funext k
    rw [part_apply,lift_axis,lift_axis,lieCoord_axis,axis_lie_of_comm G a b c L h]
  rw [← unit_expansion x,← unit_expansion y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,H]

theorem lie_B (x y : Horiz G) : part G 2 (lieCoord G (s G x) (s G y)) = B G x y := by
  rw [← Blinear_apply]
  exact lie_of_comm G 1 1 2 (Blinear G)
    (fun a b => (comm_horizontal G a b).trans (Blinear_apply G a b).symm) x y

theorem lie_D (x : Horiz G) (y : Middle G) :
    part G 3 (lieCoord G (s G x) (lift G 2 y)) = D G x y := by
  rw [← Dlinear_apply]
  apply lie_of_comm G 1 2 3 (Dlinear G)
  intro a b
  have h := comm_V G a b 0
  simp only [V,map_zero,add_zero] at h
  rw [Dlinear_apply]
  exact (congrArg (part G 3) h).trans (part_lift G _ _)

theorem kernel_lie (χ : Z (count G 3)) (a : Horiz G) :
    a ∈ kernel G χ ↔ ∀ x : Middle G,
      pairing χ (part G 3 (lieCoord G (s G a) (lift G 2 x))) = 0 := by
  simp only [mem_kernel,lie_D]

#print axioms lie_B
#print axioms lie_D
#print axioms kernel_lie
end Cyclic.Sharp.Vertical
end
