import OrdersControlOperatorCapture
import OrdersControlOperatorNorm
import OrdersPartnersConditional

/-!
# The paired intertwining operator

First condition on the first coordinate to obtain the output. Conditioning
on the translated second coordinate then transports any invariant test
back to the original function, preserving its pairing exactly. Both
operators preserve the unit ball and contract the squared L² norm.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open MeasureTheory Module
open scoped ComplexConjugate
set_option autoImplicit false
variable {d R : ℕ} (G : Model d) (L : Submodule ℚ (VecQ (dim G)))
  (hL : (H G).ideal L) (a : Vec d) (Ψ : (H G).Readout)
  (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (hI : (H G).invariantBy L Ψ)
  (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1)

include hI in
theorem forward_invariant {g : G.Readout}
    (hg : Conditional G (H G).haar (fst G) (forward G a Ψ f) g) :
    G.invariantBy (N G L) g := by
  intro x hx y
  have hproj (z) : fst G ((H G).leftAction (pack G x 0) z) = G.leftAction x (fst G z) := by
    rw [fst_action,pack_left]
  exact (hg.transform (fst_continuous G) (forward_continuous G a Ψ f)
    ((H G).haar_invariant (pack G x 0)) x hproj (c := 1)
    (fun z => (forward_side G a Ψ f hI x hx z).trans (one_mul _).symm) y).trans (one_mul _)

include hI hL in
theorem reverse_invariant {J : Submodule ℚ (VecQ d)} (hJ : G.ideal J)
    {A B : G.Readout} (hi : G.invariantBy J A)
    (hb : Conditional G (H G).haar (translated G a) (reverse G Ψ A) B) :
    G.invariantBy (J ⊓ K G L) B := by
  intro x hx y
  exact (hb.transform (lifts_translated G a).cont (reverse_continuous G Ψ A)
    ((H G).haar_invariant ((diag G).toFun (transport G a x))) x (translated_action G a x)
    (c := 1) (fun z => (reverse_diag G a Ψ A hL hI hJ hi x hx z).trans (one_mul _).symm)
    y).trans (one_mul _)

include hΨ hI hf in
theorem forward_exists :
    ∃ g : G.Readout, (∀ x, ‖g x‖ ≤ 1) ∧ G.invariantBy (N G L) g ∧
      (∫ x, ‖g x‖^2 ∂G.haar) ≤ (∫ x, ‖f x‖^2 ∂G.haar) ∧
        Conditional G (H G).haar (fst G) (forward G a Ψ f) g := by
  obtain ⟨g,hb,hg⟩ := (lifts_fst G).average (forward_continuous G a Ψ f)
    (forward_bound G a Ψ f hΨ hf)
  exact ⟨g,hb,forward_invariant G L a Ψ hI f hg,forward_contraction a hΨ hg,hg⟩

include hL hΨ hI in
theorem adjoint_exists {g : G.Readout}
    (hg : Conditional G (H G).haar (fst G) (forward G a Ψ f) g)
    {J : Submodule ℚ (VecQ d)} (hJ : G.ideal J)
    {A : G.Readout} (hA : ∀ x, ‖A x‖ ≤ 1) (hi : G.invariantBy J A) :
    ∃ B : G.Readout, (∀ x, ‖B x‖ ≤ 1) ∧ G.invariantBy (J ⊓ K G L) B ∧
      (∫ x, ‖B x‖^2 ∂G.haar) ≤ (∫ x, ‖A x‖^2 ∂G.haar) ∧ G.pairing g A = G.pairing f B := by
  obtain ⟨B,hb,hB⟩ := (lifts_translated G a).average (reverse_continuous G Ψ A)
    (reverse_bound G Ψ A hΨ hA)
  exact ⟨B,hb,reverse_invariant G L hL a Ψ hI hJ hi hB,reverse_contraction a hΨ hB,
    adjoint_pairing G a Ψ f g A B hg hB⟩

include hL hΨ hI hf

theorem operator :
    ∃ g : G.Readout, (∀ x, ‖g x‖ ≤ 1) ∧ G.invariantBy (N G L) g ∧
      (∀ D : G.Readout, G.pairing D g = (H G).pairing
        (fun z => D (fst G z) * conj (f (G.leftAction a (snd G z)))) Ψ) ∧
      ∀ J : Submodule ℚ (VecQ d), G.ideal J →
        ∀ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) → G.invariantBy J A →
          ∃ B : G.Readout, (∀ x, ‖B x‖ ≤ 1) ∧ G.invariantBy (J ⊓ K G L) B ∧
            G.pairing g A = G.pairing f B := by
  obtain ⟨g,hg,hn,_,he⟩ := forward_exists G L a Ψ hΨ hI f hf
  refine ⟨g,hg,hn,forward_pairing G a Ψ f g he,?_⟩
  intro J hJ A hA hi
  obtain ⟨B,hb,hk,_,hp⟩ := adjoint_exists G L hL a Ψ hΨ hI f he hJ hA hi
  exact ⟨B,hb,hk,hp⟩

theorem operator_capture (hR : finrank ℚ (VecQ (dim G) ⧸ L) ≤ R) :
    ∃ g : G.Readout, (∀ x, ‖g x‖ ≤ 1) ∧ G.invariantBy (N G L) g ∧
      (∀ D : G.Readout, G.pairing D g = (H G).pairing
        (fun z => D (fst G z) * conj (f (G.leftAction a (snd G z)))) Ψ) ∧
      ∀ {D : ℕ} {δ : ℝ}, G.Capture g D δ → G.Capture f (D+R) δ := by
  obtain ⟨g,hg,hn,hp,ha⟩ := operator G L hL a Ψ hΨ hI f hf
  exact ⟨g,hg,hn,hp,fun {_} {_} => AdjointTransfer.capture (L := L) ha hL hR⟩

#print axioms forward_exists
#print axioms adjoint_exists
#print axioms operator
#print axioms operator_capture
end Cyclic.Orders.Nil.Pair
