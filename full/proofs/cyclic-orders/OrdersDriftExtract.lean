import OrdersDriftClock

/-! Present a zero-mass relation by differences from one fixed
occupied label. Only the support of the relation needs to lie
in the recurrent set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
open Menu (eval cost Supported)
variable {p k : ℕ} [Fact (Nat.Prime p)] {S : ZMod p → Prop}

theorem flat_of_differences (g : ZMod p → ℝ) (a : ZMod p) (ha : S a)
    (h : ∀ w : ZMod p → ℤ, cost w ≤ 2^k →
       ∀ b : ZMod p → ZMod p, (∀ x, S (b x)) →
       (∀ z : ZMod p, eval (fun x => (b x-a)*z) w = 0) →
       IBox n U (eval (fun x => g (b x)-g a) w)) :
    Flat U n k S g := by
  intro w hw hc hz he
  let b := fun x => if S x then x else a
  have hb (x) : S (b x) := by dsimp [b];split <;> assumption
  have h₁ : eval b w = 0 :=
    (Menu.eval_eq (g:=id) w (fun x hx => if_pos (hw x hx))).trans he
  have h₂ : eval (fun x => g (b x)) w = eval g w :=
    Menu.eval_eq w (fun x hx => by simp [b,hw x hx])
  have h₃ (z : ZMod p) : eval (fun x => (b x-a)*z) w = 0 := by
    have h₄ : eval (fun x => b x - a) w = 0 := by
      rw [Menu.eval_sub,h₁,Menu.eval_constant,hz,zero_smul,sub_zero]
    rw [show eval (fun x => (b x-a)*z) w = eval (fun x => b x-a) w * z by
      simp only [eval,zsmul_eq_mul,sum_mul,mul_assoc],h₄,zero_mul]
  have H := h w hc b hb h₃
  rwa [Menu.eval_sub,h₂,Menu.eval_constant,hz,zero_smul,sub_zero] at H

#print axioms flat_of_differences
end Cyclic.Orders.Joint.Drift
end
