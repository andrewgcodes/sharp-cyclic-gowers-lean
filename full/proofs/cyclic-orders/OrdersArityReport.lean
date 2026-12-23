import OrdersArityIntegrated

/-! An integrated observation with mean error below
half the Fourier overlap suffices. The observation width and
precision may use constants different from the gain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}
variable {p A B : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


def Report (d n D j : ℕ) {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : X p (d+1) → Law I)
    (V : X p (d+1) → I → ZMod p → ℂ) (g : ZMod p → X p (d+2) → ℂ),
    eps n ≤ reportMass (fun x => (f x:ℂ)) μ V ∧
    (∀ b, Observes D j (g b)) ∧
    (𝔼 b, 𝔼 u, ‖pairTest μ V b u - g b u‖) ≤ eps (n+1)

theorem Report.pairing {D j : ℕ} (h : Report d n D j f) (hf : unit f) :
    ∃ g : X p (d+2) → ℂ, Observes D j g ∧
      eps (n+1) ≤ ‖𝔼 a, avg (fun x => (f x:ℂ)) a * g a‖ := by
  obtain ⟨I,_,μ,V,g,hm,hg,he⟩ := h
  have hB : Bdd (fun x => (f x:ℂ)) := fun x => by simpa using hf x
  obtain ⟨b,hb⟩ := mean_freeze hB μ V g hm he
  refine ⟨g b,hg b,le_trans ?_ hb⟩
  rw [Pin.half]
  linarith

theorem Report.readout (h : Report d (A*n) (B*n^(d+1)) (B*n) f)
    (hf : unit f) (hn : 1 ≤ n) : Readout d (A+B+1) n f := by
  obtain ⟨g,hg,he⟩ := h.pairing hf
  have hB : B ≤ A+B+1 := by omega
  refine ⟨g,⟨hg.1,?_⟩,(eps_le ?_).trans he⟩
  · intro a z
    exact Block.mono (g:=fun x => g (fun i => a i + (commonSlope (d+2)*x+z)))
      (k:=d+2) (D:=B*n^(d+1)) (n:=B*n) (hg.2 a z)
      (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_right _ hB)
  rw [add_mul,add_mul,one_mul]
  omega

#print axioms Report.pairing
#print axioms Report.readout

end Cyclic.Orders.Joint.Arity
end
