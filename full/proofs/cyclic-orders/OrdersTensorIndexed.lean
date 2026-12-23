import OrdersTensorAngle

/-! Keep the integral coefficient at each mixed
position. Integral entries in the original rows vanish
directly modulo one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Tube shear turns axis_integral basis_action)
open NearFour.Exact.KernelGrid (cast)
open NearFour.Exact (center center_circle)
variable (l : Vec (S.q+S.width) →ₗ[ℝ] ℝ) (γ : Fin S.d → ZMod p)


def Sheet.weight (i : Fin 3) (j : Fin S.d) (k : Fin (S.newWidth i)) : ℤ :=
  ⌊(l.comp (shear S.mixedTop))
    (axis (Fintype.equivFin S.Positions (.inr ⟨i,j,k⟩)))⌋

def Sheet.action (w : Vec S.width) (i : Fin 3) : UnitAddCircle :=
  ∑ j, ∑ k, S.weight l i j k • turns (S.nextRow i j w k)

lemma int_turn {x : ℝ} (h : ∃ a : ℤ, x = a) : turns x = 0 := by
  obtain ⟨a,rfl⟩ := h
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a,by rw [zsmul_eq_mul,mul_one]⟩

lemma Sheet.turn_sum (hl : ∀ x, integral x → ∃ z : ℤ, l x = z)
    (w : Vec S.width) (h : ∀ i j, integral (S.prev w i j)) :
    turns ((l.comp (shear S.mixedTop)) w) = ∑ i, S.action l w i := by
  let e : S.Positions ≃ Fin S.width := Fintype.equivFin _
  rw [basis_action (Reclose.shear_test S.mixedTop l hl) w,map_sum,
    ← Equiv.sum_comp e,Fintype.sum_sum_type]
  have ho (i : Σ i, Fin (1+S.d+S.d) × Fin (S.oldWidth i)) :
      turns (w (e (.inl i))) = 0 :=
    int_turn (h i.1 i.2.1 i.2.2)
  simp only [map_zsmul,ho,smul_zero,sum_const_zero,zero_add,
    Fintype.sum_sigma,Fintype.sum_prod_type]
  rfl

#print axioms int_turn
#print axioms Sheet.turn_sum

end Cyclic.Orders.Joint.Response
end
