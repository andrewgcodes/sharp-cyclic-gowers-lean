import OrdersActivationMix

/-! A large clock multiplier is used only after passing to the
exact subgroup. It is evaluated on the original field argument.
The common scalar is cancelled on the argument as well. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}

variable {p : ℕ} [Fact (Nat.Prime p)] [Fintype I]
  {r : ℕ} {U : NearFour.Vec r} {W : Submodule ℝ (NearFour.Vec r)}
open Cyclic.Orders.Joint.Drift (Space)

lemma eval_scaled (P : I → ZMod p →+ Space U W)
    (u v : I → ℤ) (t : ZMod p) :
    eval P (fun i => u i*v i) t = eval (fun i => P i ((v i : ZMod p)*t)) u := by
  rw [Probe.evaluate]
  simp only [eval,mul_smul,← zsmul_eq_mul,map_zsmul]

lemma cancel {R : AddSubgroup (Space U W)} (P : ZMod p →+ Space U W)
    {c : ℕ} (hc : 1 ≤ c) (hp : c < p) (h : ∀ t, (c • P) t ∈ R) : P 1 ∈ R := by
  have he : (c:ZMod p) ≠ 0 := by
    intro h'
    have hh := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt hp,ZMod.val_zero] at hh
    omega
  have H := h (c:ZMod p)⁻¹
  change c • P ((c:ZMod p)⁻¹) ∈ R at H
  rwa [← map_nsmul,nsmul_eq_mul,mul_inv_cancel₀ he] at H

lemma tick (P : X → ZMod p →+ Space U W)
    (x : I → Option X) (u v : I → ℤ) (b : I → ZMod p) (b₀ : ZMod p)
    (h : ∀ i, x i ≠ none → (v i:ZMod p) = b i-b₀) :
    eval (fill P ∘ x) (fun i => u i*v i) 1 =
      eval (fun i => fill P (x i) (b i-b₀)) u := by
  rw [eval_scaled]
  refine Menu.eval_eq _ ?_
  intro i _
  by_cases hi : x i = none
  · simp [hi,fill]
  rw [mul_one,h i hi]
  rfl

#print axioms tick
#print axioms cancel
end Cyclic.Orders.Joint.Activation
end
