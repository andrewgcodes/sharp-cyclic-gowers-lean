import OrdersArityTolerance

/-! The local accuracy test can be restricted to
successful reports. No agreement between their private
phases is assumed. The integrated observation is still
required on the actual law. -/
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


theorem Selected.accuracy_report {D j : ℕ} (h : Selected d n f E ξ)
    (μ : X p (d+1) → Law I) (V : X p (d+1) → I → ZMod p → ℂ)
    (S : X p (d+1) → I → Prop) (g : ZMod p → X p (d+2) → ℂ)
    (hd : eps m ≤ 𝔼 v, (μ v).probability (S v))
    (hc : ∀ v i, 0 < (μ v).mass i → S v i → E v ∧
      ∃ z : ℂ, eps a + (𝔼 x, ‖z*chi (ξ v) x - V v i x‖) ≤ ‖z‖)
    (ho : ∀ b, Observes D j (g b))
    (he : (𝔼 b, 𝔼 u, ‖pairTest μ V b u - g b u‖) ≤ eps (n+(m+a*2)+1)) :
    Report d (n+(m+a*2)) D j f := by
  refine ⟨I,inferInstance,μ,V,g,h.hit_gain S hd ?_,ho,he⟩
  intro v i hi hs
  obtain ⟨hv,z,hz⟩ := hc v i hi hs
  exact ⟨hv,mass_of_accuracy _ _ z hz⟩

#print axioms Selected.accuracy_report

end Cyclic.Orders.Joint.Arity
end
