import OrdersCoefficientsCompanion
import OrdersDenomCompanion

/-! The finite-subset formulation of Theorem 1.2, with the alternating
sum written in the forward convention. The anchors are indexed in S. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

theorem height_on (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Module ℚ V] (A : Finset H) (E : Finset (Params k H))
      (q : ↥A → V) (d : ℕ) (K : ℝ) (M B : ℕ) (P : Fin d → V),
      2 ≤ K → 1 ≤ M → 1 ≤ B → (Fintype.card H:ℝ)^(k+1)/K ≤ E.card →
      (univ.image q).card ≤ M → ∀ hi : ∀ c ∈ E, ∀ w : Word k, slot w c ∈ A,
      (∀ c (hc : c ∈ E), ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ B) ∧
        (∑ w : Word k, ((-1:ℤ)^(k-w.card)) • q ⟨slot w c,hi c hc w⟩) = ∑ i, z i • P i) →
      ∃ (S : Finset H) (hS : S ⊆ A) (r : ℕ) (u : Fin r → ↥S) (D : ℕ),
        1/K^C * Fintype.card H ≤ (S.card:ℝ) ∧
        (r:ℝ) ≤ d+(C:ℝ)*Real.logb 2 (2*K)^(k-1) ∧
        1 ≤ D ∧ Real.logb 2 D ≤ (2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C ∧
        ∀ x (hx : x ∈ S), ∃ z : Fin r → ℤ,
          (∀ i, |(z i:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C)) ∧
          q ⟨x,hS hx⟩ = ∑ i, z i • ((D:ℚ)⁻¹ • q ⟨(u i).val,hS (u i).property⟩) := by
  obtain ⟨C,hC,h⟩ := height k hk
  refine ⟨C,hC,?_⟩
  intro H V _ _ _ _ A E q d K M B P hK hM hB hE hq hi he
  let f (x : H) := if hx : x ∈ A then q ⟨x,hx⟩ else 0
  have hf (x : H) (hx : x ∈ A) : f x = q ⟨x,hx⟩ := dif_pos hx
  have ha : symbols (fun x => x ∈ A) f ≤ M := by
    refine le_trans (card_le_card ?_) hq
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hx' : x ∈ A := by simpa using hx
    exact mem_image.mpr ⟨⟨x,hx'⟩,mem_univ _,(hf x hx').symm⟩
  have ht (c : Params k H) (hc : c ∈ E) : ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧
      forwardAlt (fun w => f (slot w c)) = ∑ i, z i • P i := by
    obtain ⟨z,hz,heq⟩ := he c hc
    refine ⟨z,fun i => ?_,?_⟩
    · rw [int_abs]; exact Nat.cast_le.mpr (hz i)
    have hw : (fun w => f (slot w c)) = fun w => q ⟨slot w c,hi c hc w⟩ :=
      funext fun w => hf _ (hi c hc w)
    rw [hw]
    exact heq
  obtain ⟨S,r,u,D,hS,hρ,hr,hu,hD,hb,hfit⟩ := h (fun x => x ∈ A) (fun c => c ∈ E)
    f d K M B P hK (by exact_mod_cast hM) (by exact_mod_cast hB)
    hi (family_pr E hE) (Nat.cast_le.mpr ha) ht
  let T := univ.filter S
  have hT : T ⊆ A := fun _ hx => hS _ (mem_filter.mp hx).2
  let w : Fin r → ↥T := fun i => ⟨u i,mem_filter.mpr ⟨mem_univ _,hu i⟩⟩
  refine ⟨T,hT,r,w,D,retained_card S hρ,hr,hD,hb,?_⟩
  intro x hx
  obtain ⟨z,hz,hout⟩ := hfit x (mem_filter.mp hx).2
  refine ⟨z,hz,?_⟩
  rw [← hf x (hT hx),hout]
  exact sum_congr rfl (fun i _ => by rw [hf _ (hS _ (hu i))])

#print axioms height_on
end Cyclic.Orders.Companion
end
