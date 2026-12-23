import OrdersShortCenter

/-! Rational vector-valued bilinear maps and extension to the real
logarithmic coordinates by the standard basis. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

abbrev QBracket (d : ℕ) := VecQ d →ₗ[ℚ] VecQ d →ₗ[ℚ] VecQ d
abbrev RBracket (d : ℕ) := Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Vec d

def extendC (C : QBracket d) : RBracket d :=
  LinearMap.mk₂ ℝ (fun x y : Vec d =>
    ∑ i, y i • extendQ (C.flip (Pi.single i 1)) x)
    (by intros; simp only [map_add,smul_add,sum_add_distrib])
    (by
      intro a x y
      simp only [map_smul,Finset.smul_sum,smul_comm a])
    (by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,Finset.smul_sum,smul_eq_mul,mul_smul])

theorem extendC_apply (C : QBracket d) (x y : VecQ d) :
    extendC C (realQ x) (realQ y) = realQ (C x y) := by
  have he : (∑ i, y i • (Pi.single i 1 : VecQ d)) = y :=
    by simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using (Pi.basisFun ℚ (Fin d)).sum_repr y
  conv_rhs => rw [← he,map_sum]
  simp only [extendC,LinearMap.mk₂_apply,extendQ_apply,LinearMap.flip_apply,map_smul]
  funext j
  simp [Cyclic.Sharp.Vertical.realQ,Finset.sum_apply]

theorem extendC_unique {C : QBracket d} {A : RBracket d}
    (h : ∀ x y, A (realQ x) (realQ y) = realQ (C x y)) : extendC C = A := by
  apply LinearMap.ext
  intro x
  apply of_rational_eq
  intro y
  have he : (extendC C).flip (realQ y) = A.flip (realQ y) :=
    of_rational_eq fun z => (extendC_apply C z y).trans (h z y).symm
  exact LinearMap.congr_fun he x

namespace BCH

lemma rat_injective : Function.Injective (realQ (m := d)) := by
  intro x y h
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun h i)

lemma rational_bracket (A : RBracket d)
    (h : ∀ x y, rationalPoint (A (realQ x) (realQ y))) :
    ∃ C : QBracket d, extendC C = A := by
  choose f hf using h
  have he (x y) : realQ (f x y) = A (realQ x) (realQ y) := funext fun i => (hf x y i).symm
  let C := LinearMap.mk₂ ℚ f
    (by intro x y z; apply rat_injective
        rw [he,realQ_add,realQ_add,he,he,map_add,LinearMap.add_apply])
    (by intro a x y; apply rat_injective
        rw [he,realQ_smul,realQ_smul,he,map_smul,LinearMap.smul_apply])
    (by intro x y z; apply rat_injective
        rw [he,realQ_add,realQ_add,he,he,map_add])
    (by intro a x y; apply rat_injective
        rw [he,realQ_smul,realQ_smul,he,map_smul])
  exact ⟨C,extendC_unique fun x y => (he x y).symm⟩

#print axioms extendC_apply
#print axioms rational_bracket
end BCH
end Cyclic.Orders.Nil
end
