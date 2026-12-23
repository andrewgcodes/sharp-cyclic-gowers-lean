import OrdersDenomRank

/-! A single family of functionals produces the common linear map.
Subtracting one vector per slot preserves all supported relations. -/

noncomputable section
namespace Cyclic.Orders.Whitening
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup V] [Module ℚ V] {m R : ℕ}

variable (φ : Fin R → V →ₗ[ℚ] ℝ)

def transform : V →ₗ[ℚ] WhiteSpace R where
  toFun y := WithLp.toLp 2 fun j => φ j y
  map_add' x y := by
    apply PiLp.ext
    intro j
    exact map_add (φ j) x y
  map_smul' t x := by
    apply PiLp.ext
    intro j
    exact map_smul (φ j) t x

def combined (v : WhiteSpace R) : V →ₗ[ℚ] ℝ := ∑ j, v j • φ j

theorem inner_transform (v : WhiteSpace R) (y : V) :
    ⟪v,transform φ y⟫ = combined φ v y := by
  rw [PiLp.inner_apply,combined,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  change ⟪v j,φ j y⟫ = v j • φ j y
  rw [Real.inner_apply,smul_eq_mul,mul_comm]

variable (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V)

def offset (i : Fin m) : WhiteSpace R :=
  WithLp.toLp 2 fun j => meanAt ν X q i (φ j)

theorem inner_offset (i : Fin m) (v : WhiteSpace R) :
    ⟪v,offset φ ν X q i⟫ = meanAt ν X q i (combined φ v) := by
  rw [PiLp.inner_apply,combined,map_sum]
  apply sum_congr rfl
  intro j _
  change ⟪v j,meanAt ν X q i (φ j)⟫ = _
  rw [Real.inner_apply,map_smul,smul_eq_mul,mul_comm]

def centered (i : Fin m) (x : H) := transform φ (q x) - offset φ ν X q i

theorem inner_centered (i : Fin m) (v : WhiteSpace R) (x : H) :
    ⟪v,centered φ ν X q i x⟫ =
      combined φ v (q x) - meanAt ν X q i (combined φ v) := by
  rw [centered,inner_sub_right,inner_transform,inner_offset]

theorem zero_mean (i : Fin m) (v : WhiteSpace R) :
    ν.avg (fun ω => ⟪v,centered φ ν X q i (X i ω)⟫) = 0 := by
  simp only [inner_centered,Law.avg_sub,Law.avg_const]
  exact sub_self _

theorem relation (c : Fin m → ℚ)
    (h : ∀ ω, 0 < ν.mass ω → ∑ i, c i • q (X i ω) = 0)
    (ω : Ω) (hω : 0 < ν.mass ω) (v : WhiteSpace R) :
    ∑ i, (c i:ℝ) * ⟪v,centered φ ν X q i (X i ω)⟫ = 0 := by
  let f := combined φ v
  have hz (x : Ω) (hx : 0 < ν.mass x) :
      ∑ i, (c i:ℝ) * f (q (X i x)) = 0 := by
    have he := congrArg f (h x hx)
    simpa only [map_sum,map_smul,map_zero,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul] using he
  have hm : ∑ i, (c i:ℝ) * meanAt ν X q i f = 0 := by
    have he := ν.avg_congr (f := fun x => ∑ i, (c i:ℝ) * f (q (X i x)))
      (g := fun _ => 0) hz
    rw [ν.avg_sum (fun x i => (c i:ℝ) * f (q (X i x))),ν.avg_const] at he
    simp only [Law.avg_smul] at he
    exact he
  simp only [inner_centered,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr ((hz ω hω).trans hm.symm)

#print axioms zero_mean
#print axioms relation
end Cyclic.Orders.Whitening
end
