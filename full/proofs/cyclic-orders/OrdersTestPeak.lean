import OrdersTestSample

/-! Convert a peak in the padded Fourier moment into pointwise
control at a finite list, with a simultaneous exception bound
on the padding. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)

variable [Nonempty X] [Nonempty W]
abbrev Anchored (X : Type) := Bool × X

def attach (o : I) (s : X → I) (u : Anchored X) := if u.1 then o else s u.2

omit [Nonempty X] in
theorem sharp {d : ℕ} (hd : 1 ≤ d)
    (A : I → Z m) (f : I → ℂ) (hf : ∀ i, ‖f i‖ = 1)
    (o : I) (ha : A o = 0) (ho : f o = 1) (s : X → I)
    {M : ℕ} [NeZero M] (v : Grid M m)
    (he : ((Fintype.card (Anchored X):ℝ)^2)^(d*(J+2)) ≤
      2^(J+1) * (‖wave (A ∘ attach o s) (f ∘ attach o s) v‖^2)^(d*(J+2))) :
    let g := fun i => f i * phase (A i) v
    (d:ℝ) * loss (at_zero (g ∘ s)) ≤ 2*(Fintype.card (Anchored X):ℝ)^2 := by
  intro g
  have hh (x : Anchored X) : f (attach o s x) * phase (A (attach o s x)) v =
      at_zero (g ∘ s) x := by
    unfold attach at_zero
    split <;> simp [ha,ho,g]
  have hz (x : Anchored X) : ‖at_zero (g ∘ s) x‖ = 1 := by
    rw [← hh]
    simp [hf]
  have hn := close_power hd (by positivity) (by positivity) he
  rw [loss_eq _ hz]
  unfold wave at hn
  simp only [Function.comp_apply,hh] at hn
  linarith only [hn]

#print axioms sharp
end Cyclic.Orders.Joint.Test
end
