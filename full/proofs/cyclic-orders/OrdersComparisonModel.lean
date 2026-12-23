import OrdersComparisonAgree

/-! Produce a single homomorphism from tests on a finite box.
Only an average hypothesis about the catalogue is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Comparison
open Finset
open Cube (pr)
open Rectify (Admissible Long Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I C X V G E W : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedAddCommGroup W] {π : E →+ V} {β : W →+ G}
  {S : X → Prop} {D : I → Prop} {R L δ τ : ℝ} {M N : ℕ}
  {v : I → G →+ V} {A : I → X →+ V}
namespace Reading
variable (T : Reading π M R δ C D S v A)
variable {U Y : Type} [Fintype U] [Nonempty U] [Fintype Y] [Nonempty Y]
    {α : ℝ} {N' : ℕ} {L' : ℝ}

theorem model (h : Detects π β (Gradient.three M) N (Gradient.triple M R) L τ D v T.group)
    (ht : 0 ≤ τ) (u : U → X) (w : Y → X)
    (hu : ∀ i, S (u i)) (hv : ∀ j, S (w j))
    (hvv : ∀ i j, S (w i+w j)) (huv : ∀ i j, S (u i+w j))
    (hfit : ∀ i, Gradient.Tests β N L (T.val i) w u →
      ∃ B : X →+ G, ∃ Q : U → Prop, 1/2 ≤ pr Q ∧
      ∀ z, Q z → ∀ j, D j → Admissible π N' L' (v j (T.val i (u z) - B (u z))))
    (ha : 0 ≤ α)
    (hm : Counting.size C * α + δ ≤ (pr D - 2100*Catalogue.loss₃ C δ τ)*(1/2)) :
    ∃ F : X →+ G, α^2/2 ≤ pr (fun i => D i ∧ α^2/2 ≤ pr (fun z =>
      Admissible π (N'*M) (M*L'+N'*R) (A i (u z)-v i (F (u z))))) := by
  let E := fun i => Gradient.Tests β N L (T.val i) w u
  choose! B Q hQ hb using hfit
  let P := fun i z => E i ∧ Q i z
  apply T.common u hu P B (fun i z hz => hb i hz.1 z hz.2) ha
  have he := T.joint h ht u w hu hv hvv huv
  have h₀ : pr D - 2100*Catalogue.loss₃ C δ τ ≤ pr (fun i => D i ∧ E i) := by
    rw [sub_le_iff_le_add]
    apply le_trans _ ((Cube.union_bound _ _).trans (add_le_add le_rfl he))
    exact Cube.pr_mono fun i hi => or_iff_not_imp_right.mpr fun hh =>
      ⟨hi,of_not_not fun he' => hh ⟨hi,he'⟩⟩
  refine hm.trans ((mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_)
  exact Cube.pr_partial (fun i => D i ∧ E i) (fun i z => D i ∧ P i z)
    (fun i hi => (hQ i hi.2).trans (Cube.pr_mono fun z hz => ⟨hi.1,hi.2,hz⟩))

#print axioms model
end Reading
end Cyclic.Orders.Joint.Comparison
end
