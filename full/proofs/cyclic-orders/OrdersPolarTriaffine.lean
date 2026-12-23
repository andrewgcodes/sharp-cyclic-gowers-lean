import OrdersPolarTotalSides

/-! One affine slot times a biaffine form leaves
only its trilinear part, averaged over the three directions after
rescaling. No base vertex remains in the expression. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
variable (Q : BiAffine l s) (x : Vec l) (y : Vec s)
    (v : Fin 3 → ℝ) (u : Fin 3 → Vec l) (w : Fin 3 → Vec s)


lemma affine_third :
    third (fun T => Q.eval (aff x u T) (aff y w T)) = 0 := by
  rw [third_rect,mixed_eval (w:={0}) Q x y u w (by decide) (by decide) (by decide : (1:Fin 3) ≠ 2),
    mixed_eval (w:=∅) Q x y u w (by decide) (by decide) (by decide : (1:Fin 3) ≠ 2),sub_self]

def permutationSum :=
  v 0 * cross Q u w 1 2 + v 1 * cross Q u w 0 2 + v 2 * cross Q u w 0 1

theorem triaffine (a : ℝ) :
    alternating (fun T => affineSlot a v T * Q.eval (aff x u T) (aff y w T)) =
      -permutationSum Q v u w := by
  rw [moving_clean a v _ (affine_third Q x y u w)]
  rw [mixed_eval (w:=∅) Q x y u w (by decide) (by decide) (by decide : (1:Fin 3) ≠ 2),
    mixed_eval (w:=∅) Q x y u w (by decide) (by decide) (by decide : (0:Fin 3) ≠ 2),
    mixed_eval (w:=∅) Q x y u w (by decide) (by decide) (by decide : (0:Fin 3) ≠ 1)]
  rfl

lemma scaled_diagonal :
    -36 * permutationSum Q v u w =
      permutationSum Q (fun i => (-6:ℝ)*v i)
        (fun i => (-6:ℝ) • u i) (fun i => (-6:ℝ) • w i) / 6 := by
  simp only [permutationSum,cross,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem triaffine_sum (a : Fin (copiesDiag 3) → ℝ)
    (z : Fin (copiesDiag 3) → Vec l) (b : Fin (copiesDiag 3) → Vec s) :
    ∑ j, alternating (fun T => affineSlot (a j) v T * Q.eval (aff (z j) u T) (aff (b j) w T)) =
      permutationSum Q (fun i => (-6:ℝ)*v i)
        (fun i => (-6:ℝ) • u i) (fun i => (-6:ℝ) • w i) / 6 := by
  simp only [triaffine,sum_const,card_univ,Fintype.card_fin,show copiesDiag 3=36 from rfl,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [← scaled_diagonal]
  ring

#print axioms affine_third
#print axioms triaffine
#print axioms scaled_diagonal
#print axioms triaffine_sum

end Cyclic.Orders.Joint.Polarize
end
