import OrdersLayersFlagDefs
import OrdersLayersFlagPermute

/-! Expand the parameter integral coefficient by coefficient. On the
diagonal the chosen subset marks precisely those slots in which the
projected variable is used, each with a factor of the path parameter
minus one. The head is kept separate until polarization. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m k : ℕ}

def blend (I : Word r) (z p : Fin r → Vec m) (j : Fin r) : Vec m :=
  if j ∈ I then p j else z j

def integralSum (T : Tensor r m) (z p : Fin r → Vec m) (l : Vec m) : ℝ :=
  ∑ I : Word r, coef I.card * T (blend I z p) l

def tailForm (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m) :
    MultilinearMap ℝ (fun _ : Fin r => Vec k) (Vec m →ₗ[ℝ] ℝ) :=
  ∑ I : Word r, coef I.card • T.compLinearMap (fun j => if j ∈ I then act else vis)

lemma tailForm_apply (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m)
    (h : Fin r → Vec k) (l : Vec m) :
    tailForm T vis act h l = integralSum T (vis ∘ h) (act ∘ h) l := by
  rw [tailForm,_root_.sum_apply,LinearMap.sum_apply,integralSum]
  apply sum_congr rfl
  intro I _
  simp only [smul_apply,LinearMap.smul_apply,smul_eq_mul,MultilinearMap.compLinearMap_apply]
  have he : (fun j => (if j ∈ I then act else vis) (h j)) = blend I (vis ∘ h) (act ∘ h) := by
    funext j
    by_cases hj : j ∈ I <;> simp [blend,hj]
  rw [he]

def headForm (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m) :
    Vec k →ₗ[ℝ] Form r (Vec k) where
  toFun x := {
    toFun := fun h => tailForm T vis act h (act x)
    map_update_add' := by intros; rw [MultilinearMap.map_update_add]; rfl
    map_update_smul' := by intros; rw [MultilinearMap.map_update_smul]; rfl }
  map_add' := by
    intro x y
    apply MultilinearMap.ext
    intro h
    change tailForm T vis act h (act (x+y)) =
      tailForm T vis act h (act x) + tailForm T vis act h (act y)
    rw [map_add,map_add]
  map_smul' := by
    intro c x
    apply MultilinearMap.ext
    intro h
    change tailForm T vis act h (act (c • x)) = c • tailForm T vis act h (act x)
    rw [map_smul,map_smul]

def polynomial (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m) : Form (r+1) (Vec k) :=
  (r.factorial:ℝ)⁻¹ • LinearMap.uncurryLeft (M := fun _ : Fin (r+1) => Vec k) (headForm T vis act)

theorem polynomial_apply (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m)
    (x : Vec k) (h : Fin r → Vec k) :
    polynomial T vis act (Fin.cons x h) =
      (r.factorial:ℝ)⁻¹ * integralSum T (vis ∘ h) (act ∘ h) (act x) := by
  rw [polynomial,smul_apply,LinearMap.uncurryLeft_apply,Fin.cons_zero,Fin.tail_cons,
    ← tailForm_apply]
  rfl

theorem integralSum_symm (T : Tensor r m)
    (hs : ∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z)
    (z p : Fin r → Vec m) (l : Vec m) (σ : Equiv.Perm (Fin r)) :
    integralSum T (z ∘ σ) (p ∘ σ) l = integralSum T z p l := by
  unfold integralSum
  refine Fintype.sum_equiv σ.finsetCongr _ _ ?_
  intro I
  have he : blend I (z ∘ σ) (p ∘ σ) = blend (σ.finsetCongr I) z p ∘ σ := by
    funext j
    simp [blend,Equiv.finsetCongr_apply]
  rw [he,hs,Equiv.finsetCongr_apply,card_map]

theorem derivative (T : Tensor r m)
    (hs : ∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z)
    (vis act : Vec k →ₗ[ℝ] Vec m) (h : Fin r → Vec k) (x : Vec k) :
    linearPart (polynomial T vis act) h x =
      integralSum T (vis ∘ h) (act ∘ h) (act x) +
        ∑ i, integralSum T (vis ∘ Function.update h i x) (act ∘ Function.update h i x)
          (act (h i)) := by
  have he (y : Vec k) (u : Fin r → Vec k) (σ : Equiv.Perm (Fin r)) :
      polynomial T vis act (Fin.cons y (u ∘ σ)) = polynomial T vis act (Fin.cons y u) := by
    rw [polynomial_apply,polynomial_apply]
    exact congrArg ((r.factorial:ℝ)⁻¹ * ·) (integralSum_symm T hs (vis ∘ u) (act ∘ u) _ σ)
  rw [permute _ he]
  simp only [polynomial_apply,← mul_sum,← mul_add]
  rw [mul_inv_cancel_left₀ (by positivity : (r.factorial:ℝ) ≠ 0)]

#print axioms polynomial_apply
#print axioms derivative
end Cyclic.Orders.Flag.Primitive
end
