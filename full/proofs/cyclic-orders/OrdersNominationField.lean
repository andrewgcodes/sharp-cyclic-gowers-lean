import OrdersNominationTransfer

/-! A single field relation kills every entry of the aggregate
ordinary tensor. No support intersection between different words
is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I H J : Type} [Fintype J] {p : ℕ} [NeZero p]

theorem field_tensor {Z : ZMod p → I → ℝ} {α : I → ZMod p} (hZ : RegularLift Z α)
    (w : J → ℤ) (b b' : J → ZMod p) (x : J → H → ℝ) (v : J → H → ℤ)
    (hv : ∀ j t, x j t = (v j t : ℝ))
    (he : ∀ t, eval (fun j => (b j-b' j)*(v j t : ZMod p)) w = 0) :
    Integral (eval (fun j => times (Z (b j) - Z (b' j)) (x j)) w) := by
  obtain ⟨β,hβ⟩ := hZ
  apply integer_iff.mpr
  rintro ⟨i,t⟩
  have hx (j) :
      circle (times (Z (b j) - Z (b' j)) (x j) (i,t)) =
        ZMod.toAddCircle (α i*((b j-b' j)*(v j t : ZMod p))) := by
    rw [times,Pi.sub_apply,hv,mul_comm,← zsmul_eq_mul,map_zsmul,map_sub,
      hβ,hβ,add_sub_add_left_eq_sub,←map_sub,←map_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  simp only [eval,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,hx]
  simpa only [eval,mul_sum,mul_smul_comm,map_sum,map_zsmul,mul_zero,map_zero] using
    congrArg (fun t => ZMod.toAddCircle (α i * t)) (he t)

theorem line_digits {Y : ZMod p → I → ℝ} {α : I → ZMod p} (hY : RegularLift Y α)
    {n b : ℕ} (h : ∀ z, Bounded n (Y z)) (w : J → ℤ) (x : J → ZMod p)
    (hw : cost w ≤ 2^b) (hw' : ∑ j, w j = 0) (hr : eval x w = 0) :
    ∃ v : I → ℤ, (∀ i, (v i).natAbs ≤ 2^(b+n)) ∧ ∀ i, (v i:ℝ) = eval (Y ∘ x) w i := by
  have H := hY.word w hw' x
  rw [hr] at H
  exact int_vector H.zero (eval_bounded (fun j _ => h (x j)) hw)

#print axioms field_tensor
#print axioms line_digits
end Cyclic.Orders.Joint.Menu
end
