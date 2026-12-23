import OrdersTensorAction

/-! Evaluate all weights on the original basis
before choosing any tests. Integral probes use their actual
integer coordinates in this common decomposition. -/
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
open Reclose (Cells slot residueMap)
variable {S l}


lemma integer_floor {d : ℕ} {l : Vec d →ₗ[ℝ] ℝ} {w : Vec d}
    (hl : ∀ x, integral x → ∃ z : ℤ, l x = z) (hw : integral w) :
    ⌊l w⌋ = ∑ v, ⌊l (axis v)⌋ * ⌊w v⌋ := by
  apply Int.cast_injective (α:=ℝ)
  have hf {x : ℝ} (hx : ∃ m : ℤ, x = m) : (⌊x⌋:ℝ) = x := by
    obtain ⟨m,rfl⟩ := hx
    rw [Int.floor_intCast]
  rw [hf (hl w hw),basis_action hl,Int.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Int.cast_mul,hf (hw v),zsmul_eq_mul]

lemma Sheet.weight_sum (hl : ∀ x, integral x → ∃ z : ℤ, l x = z)
    (i : Fin 3) (j : Fin S.d) (k : Fin (S.newWidth i)) :
    S.weight l i j k = ∑ v, ⌊l (axis v)⌋ * S.weight (LinearMap.proj v) i j k :=
  integer_floor hl (Reclose.shear_integer S.mixedTop
    (axis_integral (Fintype.equivFin S.Positions (.inr ⟨i,j,k⟩))))

variable (S) in
def Sheet.generators (γ : Fin S.d → ZMod p) (v : Fin (S.q+S.width)) :
    Cells S.newWidth → ZMod p := fun u => S.frequency (LinearMap.proj v) γ u.1 u.2

lemma Sheet.frequency_slot [Fact (Nat.Prime p)] (hl : ∀ x, integral x → ∃ z : ℤ, l x = z)
    (i : Fin 3) : S.frequency l γ i = Reclose.slot S.newWidth (S.generators γ) i l := by
  funext k
  change (∑ j, S.weight l i j k • γ j) =
    (∑ v, ⌊l (axis v)⌋ • S.generators γ v) ⟨i,k⟩
  simp only [Sheet.weight_sum hl,Finset.sum_smul,mul_smul,Finset.sum_apply,Pi.smul_apply,
    Sheet.generators,Sheet.frequency,Finset.smul_sum]
  exact Finset.sum_comm

#print axioms integer_floor
#print axioms Sheet.weight_sum
#print axioms Sheet.frequency_slot

end Cyclic.Orders.Joint.Response
end
