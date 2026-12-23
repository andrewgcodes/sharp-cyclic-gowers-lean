import OrdersArityMarked

/-! Only successful reports on a popular mark
need a Fourier lower bound. The other report values cannot
decrease the overlap. -/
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


variable {μ : X p (d+1) → Law I} {V : X p (d+1) → I → ZMod p → ℂ}

theorem hit_mass (D : X p (d+1) → I → Prop)
    (hd : eps m ≤ 𝔼 h, (μ h).probability (D h))
    (hc : ∀ h i, 0 < (μ h).mass i → D h i → E h ∧ eps a ≤ ‖hat (V h i) (ξ h)‖^2) :
    eps (m+a) ≤ retainedMass E ξ μ V := by
  rw [Ordered.eps_add']
  refine (mul_le_mul_of_nonneg_right hd (eps_pos _).le).trans ?_
  rw [expect_mul,retainedMass]
  refine expect_le_expect fun h _ => ?_
  rw [Law.probability,← Law.avg_mul]
  refine (μ h).avg_mono fun i hi => ?_
  by_cases hx : D h i
  · obtain ⟨he,ha⟩ := hc h i hi hx
    rw [if_pos hx,one_mul,if_pos he]
    exact ha
  rw [if_neg hx,zero_mul]
  split
  · exact sq_nonneg _
  exact le_rfl

theorem Selected.hit_gain (h : Selected d n f E ξ) (D : X p (d+1) → I → Prop)
    (hd : eps m ≤ 𝔼 v, (μ v).probability (D v))
    (hc : ∀ v i, 0 < (μ v).mass i → D v i → E v ∧ eps a ≤ ‖hat (V v i) (ξ v)‖^2) :
    eps (n+(m+a)) ≤ reportMass (fun x => (f x:ℂ)) μ V :=
  h.gain (hit_mass D hd hc)

#print axioms hit_mass
#print axioms Selected.hit_gain

end Cyclic.Orders.Joint.Arity
end
