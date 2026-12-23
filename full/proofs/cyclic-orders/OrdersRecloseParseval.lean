import OrdersRecloseDiscrepancy

/-! An arbitrary heavy graph already forces a
fifth-norm lower bound. Reselection is valid only when the
desired conclusion does not prescribe the original graph. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis S_axis)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {p n d : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p 3 → Prop} {ξ : X p 3 → ZMod p}


lemma axis_second_moment (i : Fin (d+1)) (f : ZMod p → ℝ) (a : X p d) :
    energy (S f ∘ axis i a) = ∑ b, freqMass f a b ^ 2 := by
  have h := Gowers.parseval (fun y => (autocorrR (faceFn f a) y:ℂ))
  simp only [hat_autocorrR,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  simpa only [energy,Function.comp_apply,S_axis,freqMass] using h.symm

theorem heavy_fifth (h : Triple n f E ξ) :
    eps (3*n) ≤ Gowers.U 5 (fun x => (f x:ℂ)) ^ (2^5) := by
  have hd := mul_le_mul_of_nonneg_right h.popular (sq_nonneg (eps n))
  rw [show 3*n = n+n*2 by omega,Ordered.eps_add',eps_pow]
  refine hd.trans ?_
  rw [Gowers.pr_expect,expect_mul]
  change _ ≤ Gowers.U (4+1) _ ^ (2^(4+1))
  rw [← Gowers.S_sq]
  change _ ≤ energy (S (d:=3+1) f)
  rw [energy_axis (0:Fin (3+1))]
  refine expect_le_expect fun a _ => ?_
  rw [axis_second_moment]
  by_cases ha : E a
  · rw [if_pos ha,one_mul]
    exact (pow_le_pow_left₀ (eps_pos _).le (h.heavy a ha) 2).trans
      (single_le_sum (fun j _ => sq_nonneg (freqMass f a j)) (mem_univ (ξ a)))
  rw [if_neg ha,zero_mul]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem heavy_input (h : Triple n f E ξ) :
    eps n ≤ Gowers.U 5 (fun x => (f x:ℂ)) := by
  by_contra! hlt
  have he := pow_lt_pow_left₀ hlt (U_nonneg 5 _) (by decide : (2:ℕ)^5 ≠ 0)
  rw [← eps_pow] at he
  exact he.not_ge ((eps_le (by norm_num;omega : 3*n ≤ n*2^5)).trans (heavy_fifth h))

#print axioms axis_second_moment
#print axioms heavy_fifth
#print axioms heavy_input

end Cyclic.Orders.Joint.Response
end
