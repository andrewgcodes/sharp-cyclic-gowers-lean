import OrdersBracketDynkin
import OrdersShortRaw
import OrdersDenomMatrixGroup

/-! Identify the rational bracket in the ordered model of a weighted
unitriangular block with the associative matrix commutator. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Sharp.Vertical
open scoped Classical Matrix
set_option autoImplicit false
variable {d : ℕ}

theorem Model.adj_of_comm_line (G : Model d) (u y z : Vec d)
    (h : ∀ t : ℝ, G.log (G.comm u (G.exp (t • y))) = t • z) :
    G.adj u y = z + y := by
  obtain ⟨p,hp,_,he⟩ := G.bracket_ray z y
  have hh (t : ℝ) (ht : t ≠ 0) : G.adj u y - (z+y) = t • p t := by
    apply (smul_right_inj ht).mp
    rw [smul_sub,← map_smul,G.adj_apply,smul_smul,← sq,← he,← h t,logMul,
      G.exp_log,comm,inv_prod,← G.assoc _ (G.inv u),G.inv_mul_cancel_right]
  have h₀ : G.adj u y - (z+y) = (0:ℝ) • p 0 := by
    funext i
    exact BCH.continuous_zero continuous_const
      ((continuous_apply i).comp (continuous_id.smul hp)) (fun t ht => congrFun (hh t ht) i)
  rw [zero_smul] at h₀
  exact sub_eq_zero.mp h₀

theorem Raw.bracketQ_axes (R : Raw d) (h : R.UnitComm) (i j : Fin d) :
    extendC R.model.bracketQ (axis i 1) (axis j 1) = R.commAxis i j 1 1 := by
  let z := R.commAxis i j 1 1
  have ha (i : Fin d) (s : ℝ) : s • axis i 1 = axis i s := by
    funext k
    by_cases hk : k = i <;> simp [axis,hk]
  have he (s : ℝ) : R.model.adj (R.model.exp (s • axis i 1)) (axis j 1) =
      s • z + axis j 1 := by
    apply R.model.adj_of_comm_line
    intro t
    rw [ha,ha,R.model.exp_axis,R.model.exp_axis,R.commAxis_eq h]
    unfold z
    rcases h i j with hz|⟨k,hk⟩|⟨k,hk⟩
    · simp [hz]
    · rw [hk,hk,R.model.log_axis,mul_one,smul_smul,mul_comm t s,ha]
    · rw [hk,hk,R.model.log_axis,mul_one,← ha k (-1),smul_smul,smul_smul,ha]
      congr 1; ring
  have hd := R.model.adj_deriv (axis i 1) (axis j 1)
  simp only [he] at hd
  exact hd.unique (by simpa using
    (((hasDerivAt_id' (0:ℝ)).smul_const z).add_const (axis j 1)))

namespace Tri
variable {ι : Type} [Fintype ι] (w : ι → ℕ)

def strictR : Vec (dim w) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := strict w
  map_add' := by
    intro x y; ext i j; by_cases h : w i < w j <;> simp [strict,h]
  map_smul' := by
    intro t x; ext i j; by_cases h : w i < w j <;> simp [strict,h]

def strictQ : VecQ (dim w) →ₗ[ℚ] Matrix ι ι ℚ where
  toFun x := Matrix.of fun a b => if h : w a < w b then x (key w a b h) else 0
  map_add' := by
    intro x y; ext i j; by_cases h : w i < w j <;> simp [h]
  map_smul' := by
    intro t x; ext i j; by_cases h : w i < w j <;> simp [h]

theorem strictQ_key (x : VecQ (dim w)) {a b : ι} (h : w a < w b) :
    strictQ w x a b = x (key w a b h) := dif_pos h

theorem strictQ_off (x : VecQ (dim w)) {a b : ι} (h : ¬ w a < w b) :
    strictQ w x a b = 0 := dif_neg h

theorem strictQ_inj : Function.Injective (strictQ w) := by
  intro x y h
  funext i; revert i
  refine keys w ?_
  intro a b hab
  rw [← strictQ_key w x hab,h,strictQ_key]

theorem strictQ_real (x : VecQ (dim w)) (i j : ι) :
    (strictQ w x i j : ℝ) = strictR w (realQ x) i j := by
  by_cases h : w i < w j
  · rw [strictQ_key w x h]
    exact (strict_key w (realQ x) h).symm
  rw [strictQ_off w x h,Rat.cast_zero]
  exact (strict_off w _ h).symm

variable [DecidableEq ι] (k : ℕ) (hw : ∀ i, w i ≤ k)

theorem strictR_axes (i j : Fin (dim w)) :
    strictR w (extendC (model w k hw).bracketQ (axis i 1) (axis j 1)) =
      strictR w (axis i 1) * strictR w (axis j 1) -
        strictR w (axis j 1) * strictR w (axis i 1) := by
  rw [model,Raw.bracketQ_axes _ (unit_comm w k hw)]
  revert i j
  refine keys w ?_
  intro a b h
  refine keys w ?_
  intro c d g
  have he := basic_comm w k hw h g 1 1
  rw [read,add_right_inj] at he
  change strict w _ = strict w _ * strict w _ - strict w _ * strict w _
  rw [he,strict_axis w h,strict_axis w g]

theorem strictR_bracket (x y : Vec (dim w)) :
    strictR w (extendC (model w k hw).bracketQ x y) =
      strictR w x * strictR w y - strictR w y * strictR w x := by
  have h (i : Fin (dim w)) :
      strictR w (extendC (model w k hw).bracketQ (axis i 1) y) =
        strictR w (axis i 1) * strictR w y - strictR w y * strictR w (axis i 1) := by
    rw [← unit_expansion y]
    simp only [map_sum,map_smul,strictR_axes,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc,smul_sub,sum_sub_distrib]
  rw [← unit_expansion x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,smul_sub,sum_sub_distrib]

theorem strictQ_bracket (x y : VecQ (dim w)) :
    strictQ w ((model w k hw).bracketQ x y) =
      strictQ w x * strictQ w y - strictQ w y * strictQ w x := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  rw [strictQ_real,← extendC_apply,strictR_bracket]
  simp only [Matrix.sub_apply,Matrix.mul_apply,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,
    strictQ_real]

#print axioms strictQ_bracket
end Tri
end Cyclic.Orders.Nil
end
