import OrdersBracketForwardResidual
import OrdersBracketForwardStar

/-! Use the simultaneous star identities only on the cubes where
the original representation holds. Projection preserves both error
measures, and one lower alphabet works on the whole cover. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false
variable {k j a b L M d r : ℕ} {η : ℝ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

namespace ForwardII

lemma alt_subtract (g Z : Word k → ℝ) :
    alt (fun t => g t - Z t) = alt g - alt Z := by
  simp only [alt,smul_sub,sum_sub_distrib]

lemma subtract_rows {x : Params k K} (ρ : K →+ H) {g : H → ℝ} {Z : K → ℝ}
    {P : Fin d → H → ℝ} {z : Word k → Fin d → ℤ} {f : Word k → H → ℝ}
    {B : Fin r → H → ℝ} {w : Word k → Fin r → ℤ} {A : Word k → K → ℝ}
    (hg : alt (fun t => g (slot t (mapCube ρ x))) =
      ∑ t, ((∑ i, (z t i : ℝ) * P i (slot t (mapCube ρ x))) + f t (slot t (mapCube ρ x))))
    (hw : (∑ i, ∑ t, (z t i : ℝ) * P i (slot t (mapCube ρ x))) -
      alt (fun t => Z (slot t x)) =
        ∑ t, ∑ i, (w t i : ℝ) * B i (slot t (mapCube ρ x)))
    (hA : ∀ t, A t (slot t x) =
      f t (ρ (slot t x)) + ∑ i, (w t i : ℝ) * B i (ρ (slot t x))) :
    alt (fun t => g (ρ (slot t x)) - Z (slot t x)) = ∑ t, A t (slot t x) := by
  simp only [map_slot] at hA ⊢
  rw [alt_subtract,hg,Finset.sum_add_distrib,Finset.sum_comm]
  simp only [hA,Finset.sum_add_distrib,← hw]
  abel

theorem transfer [Fintype H] [Fintype K] {δ : ℝ} (ρ : K →+ H) (hρ : Function.Surjective ρ)
    (hL : 2 ≤ L) (hM : L ≤ M)
    {g : H → ℝ} {P : Fin d → H → ℝ} {z : Params k H → Word k → Fin d → ℤ}
    {S : Finset (H → ℝ)} (hs : S.card ≤ 2^L)
    (hS : ∀ f ∈ S, (npBalls H (j-1) L).near L f)
    (hg : pr (fun c : Params k H => ¬ ∃ f : Word k → H → ℝ, (∀ w, f w ∈ S) ∧
      alt (fun w => g (slot w c)) =
        ∑ w, ((∑ i, (z c w i:ℝ) * P i (slot w c)) + f w (slot w c))) ≤ η)
    {v : Fin d → H → ℝ} (hv : pr (fun c => ¬∀ i, Star j (fun t => z c t i) (v i) c) ≤ δ)
    {Z : K → ℝ} (hr : r ≤ M) {B : Fin r → H → ℝ} (hB : ∀ i, NP (j-1) M (B i))
    (hw : ∀ (x : Params k K) (c : Params k H), (∀ t, ρ (slot t x) = slot t c) →
      (∀ i, Star j (fun t => z c t i) (v i) c) →
      ∃ w : Word k → Fin r → ℤ, (∀ t i, |w t i| ≤ (2:ℤ)^M) ∧
        (∑ i, ∑ t, (z c t i:ℝ) * P i (slot t c)) - alt (fun t => Z (slot t x)) =
          ∑ t, ∑ i, (w t i : ℝ) * B i (slot t c)) :
    VertexExpansion k (j-1) (M^5) (η+δ) (fun x => g (ρ x) - Z x) := by
  obtain ⟨T,hT,ht,hres⟩ := residual ρ hL hM hs hS hr hB
  rw [← map_pr ρ hρ] at hg hv
  refine ⟨T,hT,ht,Moments.combine hg hv ?_⟩
  intro x hx hstar
  obtain ⟨f,hf,ha⟩ := not_not.mp hx
  obtain ⟨w,hwb,hwe⟩ := hw x (mapCube ρ x) (map_slot ρ x) (not_not.mp hstar)
  choose A hA he using fun t => hres (f t) (hf t) (w t) (hwb t) (slot t x)
  exact not_not.mpr ⟨A,hA,subtract_rows ρ ha hwe he⟩

#print axioms subtract_rows
#print axioms transfer
end ForwardII
end Cyclic.Orders.Agreement
end
