import OrdersBracketForwardDefs
import OrdersDescentNPCandidates

/-! Freeze the residual value at each vertex and the integer row from
the lower carry. Both alphabets are fixed before choosing a cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false
variable {k j a b L M d r : ℕ} {η : ℝ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

namespace ForwardII

lemma row_bits (hL : 2 ≤ L) (hM : L ≤ M) (hr : r ≤ M) :
    L + (L+2)*L + (M+2)*r ≤ M^5 := by
  have ha : L + (L+2)*L + (M+2)*r ≤ M + (M+2)*M + (M+2)*M := by gcongr
  have h₂ : 2 ≤ M := hL.trans hM
  have h₃ : 2^3 ≤ M^3 := Nat.pow_le_pow_left h₂ _
  have hq := Nat.mul_le_mul_left (M^2) h₃
  rw [show M^2*M^3 = M^5 by ring] at hq
  exact ha.trans (le_trans (by nlinarith only [h₂,Nat.mul_le_mul_left M h₂]) hq)

lemma row_complexity (hL : 2 ≤ L) (hM : L ≤ M) (hr : r ≤ M) :
    L*L + r*M ≤ M^5 :=
  le_trans (by nlinarith) (row_bits hL hM hr)

theorem residual (ρ : K →+ H) (hL : 2 ≤ L) (hM : L ≤ M)
    {S : Finset (H → ℝ)} (hs : S.card ≤ 2^L)
    (hS : ∀ f ∈ S, (npBalls H j L).near L f) (hr : r ≤ M)
    {B : Fin r → H → ℝ} (hB : ∀ i, NP j M (B i)) :
    ∃ T : Finset (K → ℝ), T.card ≤ 2^(M^5) ∧ (∀ g ∈ T, NP j (M^5) g) ∧
      ∀ f ∈ S, ∀ (z : Fin r → ℤ), (∀ i, |z i| ≤ (2:ℤ)^M) →
        ∀ x : K, ∃ g ∈ T, g x = f (ρ x) + ∑ i, (z i : ℝ)*B i (ρ x) := by
  obtain ⟨U,hU,hu,he⟩ := npBalls_candidates_bits hS hs
  let F := fun (q : (H → ℝ) × (Fin r → Freeze.Digit M)) (x : K) =>
    q.1 (ρ x) + ∑ i, ((q.2 i).val : ℝ) * B i (ρ x)
  refine ⟨(U ×ˢ univ).image F,?_,?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_product,card_univ]
    refine (Nat.mul_le_mul hU (Freeze.card_rows M r)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (row_bits hL hM hr)
  · intro g hg
    obtain ⟨⟨f,z⟩,hq,rfl⟩ := mem_image.mp hg
    have hZ := NP.combination hB (fun i => ((z i).val:ℝ))
    rw [Fintype.card_fin] at hZ
    exact (((hu f (mem_product.mp hq).1).add hZ).comp ρ).mono (row_complexity hL hM hr)
  intro f hf z hz x
  obtain ⟨g,hg,heq⟩ := he f hf (ρ x)
  let q : Fin r → Freeze.Digit M := fun i => ⟨z i,mem_Icc.mpr (abs_le.mp (hz i))⟩
  refine ⟨F (g,q),mem_image_of_mem _ (mem_product.mpr ⟨hg,mem_univ _⟩),?_⟩
  rw [heq]

#print axioms residual
end ForwardII
end Cyclic.Orders.Agreement
end
