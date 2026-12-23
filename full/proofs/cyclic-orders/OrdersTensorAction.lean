import OrdersTensorIndexed

/-! A product line whose pair discrepancy is an
integer vector gives an ordinary cyclic character in its
fixed single coordinate. The coefficient matrix may have
arbitrary height. -/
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


def Sheet.frequency (i : Fin 3) (k : Fin (S.newWidth i)) : ZMod p :=
  ∑ j, S.weight l i j k • γ j

def Sheet.Characters [NeZero p] :=
  ∀ j x, turns (S.X x j) = ZMod.toAddCircle (γ j*x)

lemma Sheet.Bounded.characters [NeZero p] {S : Sheet p} (h : S.Bounded D n r q a) :
    ∃ γ, S.Characters γ := by
  choose γ hg using h.lifted.character
  refine ⟨γ,?_⟩
  intro j x
  obtain ⟨m,hm⟩ := hg j x
  rw [hm,map_add,int_turn ⟨m,rfl⟩,add_zero,ZMod.toAddCircle_apply]
  rfl

lemma Sheet.action_eval [NeZero p] (hγ : S.Characters γ)
    (w : Vec S.width) (i : Fin 3) (x : ZMod p) (z : Fin (S.newWidth i) → ℤ)
    (hw : ∀ j, S.nextRow i j w = S.X x j • cast (S.newWidth i) z) :
    S.action l w i = ZMod.toAddCircle (ev (S.frequency l γ i) z * x) := by
  rw [Sheet.action,Finset.sum_comm,ev,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Sheet.frequency,smul_sum,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hw,Pi.smul_apply,smul_eq_mul]
  change S.weight l i j k • turns (S.X x j * (z k:ℝ)) = _
  rw [mul_comm (S.X x j),← zsmul_eq_mul,map_zsmul,hγ,← map_zsmul,← map_zsmul]
  congr 1
  simp only [zsmul_eq_mul]
  ring

#print axioms Sheet.Bounded.characters
#print axioms Sheet.action_eval

end Cyclic.Orders.Joint.Response
end
