import OrdersAritySelected

/-! Use Parseval to recover the norm of the same
input from a selected graph, with no dependence on the arity
in the incoming bit scale. Only conclusions about the signal
can use this reselection. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n b p : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


theorem Selected.power (h : Selected d n f E ξ) :
    eps (3*n) ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) ^ (2^(d+3)) := by
  have hd := mul_le_mul_of_nonneg_right h.popular (sq_nonneg (eps n))
  rw [show 3*n = n+n*2 by omega,Ordered.eps_add',eps_pow]
  refine hd.trans ?_
  rw [Gowers.pr_expect,expect_mul]
  change _ ≤ Gowers.U (d+2+1) _ ^ (2^(d+2+1))
  rw [← Gowers.S_sq]
  change _ ≤ energy (S (d:=d+1+1) f)
  rw [energy_axis (0:Fin (d+1+1))]
  refine expect_le_expect fun a _ => ?_
  rw [Response.axis_second_moment]
  by_cases ha : E a
  · rw [if_pos ha,one_mul]
    exact (pow_le_pow_left₀ (eps_pos _).le (h.heavy a ha) 2).trans
      (single_le_sum (fun j _ => sq_nonneg (freqMass f a j)) (mem_univ (ξ a)))
  rw [if_neg ha,zero_mul]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem Selected.input (h : Selected d n f E ξ) :
    eps n ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) := by
  by_contra! hlt
  have he := pow_lt_pow_left₀ hlt (U_nonneg (d+3) _) (by positivity : (2:ℕ)^(d+3) ≠ 0)
  rw [← eps_pow] at he
  have hb : 3 ≤ 2^(d+3) := (show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hj : 3*n ≤ n*2^(d+3) := by rw [mul_comm 3]; exact Nat.mul_le_mul_left n hb
  exact he.not_ge ((eps_le hj).trans h.power)

#print axioms Selected.power
#print axioms Selected.input

end Cyclic.Orders.Joint.Arity
end
