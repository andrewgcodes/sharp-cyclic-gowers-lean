import OrdersArityWitness

/-! A report may depend on the label tuple. Its
Fourier mass at the selected atom is only needed in the
mean over the marked tuples and the report law. -/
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
variable {I : Type} [Fintype I] {m a : ℕ}


def retainedMass (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p)
    (μ : X p (d+1) → Law I) (V : X p (d+1) → I → ZMod p → ℂ) :=
  𝔼 h, (μ h).avg fun i => if E h then ‖hat (V h i) (ξ h)‖^2 else 0

lemma Selected.derivative (h : Selected d n f E ξ) (v : X p (d+1)) (hv : E v) :
    eps n ≤ ‖hat (der (fun x => (f x:ℂ)) v) (ξ v)‖^2 := by
  have he : der (fun x => (f x:ℂ)) v = fun y => (faceFn f v y:ℂ) := by
    funext y
    simp only [der,Flag.corner,twist_real,faceFn,Complex.ofReal_prod]
  rw [he]
  exact h.heavy v hv

theorem Selected.weighted (h : Selected d n f E ξ)
    (μ : X p (d+1) → Law I) (V : X p (d+1) → I → ZMod p → ℂ) :
    eps n * retainedMass E ξ μ V ≤ reportMass (fun x => (f x:ℂ)) μ V := by
  rw [retainedMass,reportMass,mul_comm,expect_mul]
  refine expect_le_expect fun v _ => ?_
  rw [← Law.avg_mul]
  refine (μ v).avg_mono fun i _ => ?_
  rw [mul_comm]
  apply le_trans _ (atom_le_mass _ _ (ξ v))
  by_cases hv : E v
  · rw [if_pos hv]
    exact mul_le_mul_of_nonneg_right (h.derivative v hv) (sq_nonneg _)
  rw [if_neg hv,mul_zero]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Selected.gain (h : Selected d n f E ξ)
    {μ : X p (d+1) → Law I} {V : X p (d+1) → I → ZMod p → ℂ}
    (hm : eps m ≤ retainedMass E ξ μ V) :
    eps (n+m) ≤ reportMass (fun x => (f x:ℂ)) μ V := by
  rw [Ordered.eps_add']
  exact (mul_le_mul_of_nonneg_left hm (eps_pos _).le).trans (h.weighted μ V)

#print axioms Selected.derivative
#print axioms Selected.weighted
#print axioms Selected.gain

end Cyclic.Orders.Joint.Arity
end
