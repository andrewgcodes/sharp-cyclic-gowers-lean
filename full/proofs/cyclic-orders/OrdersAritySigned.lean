import OrdersAritySparseAtom

/-! A signed comparison on the original mask controls
the total Fourier overlap with no loss for the number of
labels. The phase factor that sees only the tuple is free. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n b p : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
variable {I : Type} [Fintype I] {m a : ℕ}


def directMass (f : ZMod p → ℂ) (V : X p (d+1) → ZMod p → ℂ) :=
  𝔼 h, sharedMass (der f h) (V h)

theorem Selected.signed (h : Selected d n f E ξ)
    (V : X p (d+1) → ZMod p → ℂ) (b : X p (d+1) → ℂ) (hb : Bdd b)
    {κ : ℝ} (hk : 0 ≤ κ)
    (hc : κ ≤ 𝔼 v, if E v then (b v * hat (V v) (ξ v)).re else 0) :
    eps n * κ^2 ≤ directMass (fun x => (f x:ℂ)) V := by
  let Z (v : X p (d+1)) := if E v then ‖hat (V v) (ξ v)‖ else 0
  have hm : κ ≤ 𝔼 v, Z v := by
    refine hc.trans (expect_le_expect fun v _ => ?_)
    unfold Z
    by_cases hv : E v
    · rw [if_pos hv,if_pos hv]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb v)
    rw [if_neg hv,if_neg hv]
  have he : (𝔼 v, Z v)^2 ≤ 𝔼 v, Z v^2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ Z (fun _ => (1:ℝ))
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hk hm 2).trans he) (eps_pos _).le).trans ?_
  rw [mul_expect,directMass]
  refine expect_le_expect fun v _ => ?_
  apply le_trans _ (atom_le_mass _ _ (ξ v))
  unfold Z
  by_cases hv : E v
  · rw [if_pos hv]
    exact mul_le_mul_of_nonneg_right (h.derivative v hv) (sq_nonneg _)
  rw [if_neg hv,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

#print axioms Selected.signed

end Cyclic.Orders.Joint.Arity
end
