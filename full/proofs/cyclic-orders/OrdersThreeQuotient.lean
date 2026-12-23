import OrdersThreeHeights

/-! Conjugate once to match the cyclic pairing.
The quotient and word metrics use the same Lipschitz constant,
and every orbit sample equals the original Heisenberg sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}
open Gowers Finset
variable {N : ℕ} [NeZero N]


lemma conjugate_decoder {A L : ℝ} {F : H d → ℂ} (hL : 0 ≤ L) (h : H.Decoder A L F) :
    (current d).Decoder A L (fun x => conj (F (H.read x))) := by
  apply current_decoder (F:=fun x => conj (F x)) hL
  refine ⟨fun x => by rw [Complex.norm_conj]; exact h.1 x,fun x y => ?_⟩
  rw [← map_sub,Complex.norm_conj]
  exact h.2 x y

theorem sample {A L : ℝ} {F : H d → ℂ} (hL : 0 ≤ L) (h : H.Decoder A L F)
    (g : H d) :
    ∃ U : (current d).Space → ℂ, (∀ x, ‖U x‖ ≤ A) ∧ LipschitzWith ⟨L,hL⟩ U ∧
      (current d).WordLipschitz ⟨L,hL⟩ U ∧
      ∀ x : ZMod N, conj (U (QuotientGroup.mk ((current d).ofVec g.pack ^ x.val))) =
        F (g.orbit x) := by
  obtain ⟨U,hU,hb,hl⟩ := (conjugate_decoder hL h).quotient hL
  refine ⟨U,hb,hl,(current d).word_lipschitz hl,fun x => ?_⟩
  rw [← (current d).ofVec_pow]
  change conj (U ((current d).project ((current d).pow g.pack x.val))) = _
  rw [hU,current_pow,H.read_pack,Complex.conj_conj]
  rfl

#print axioms conjugate_decoder
#print axioms sample

end Cyclic.Orders.Joint.Three
end
