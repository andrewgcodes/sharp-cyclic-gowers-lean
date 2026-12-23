import OrdersDenomCompanionMetric

/-! Theorem 1.3 on the actual finite subset, with the forward difference
and a cardinality hypothesis on the specified family of internal cubes.
Each generator has one source and all use the same denominator. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Counting
open scoped Classical ENNReal
set_option autoImplicit false

variable {k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]

lemma family_pr (E : Finset (Params k H)) {K : ℝ}
    (h : (Fintype.card H:ℝ)^(k+1)/K ≤ E.card) :
    1/K ≤ Cube.pr (fun c => c ∈ E) := by
  rw [Cube.pr_num,le_div_iff₀ (size_pos _)]
  have he : num (fun c => c ∈ E) = (E.card:ℝ) := by
    unfold num
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext c
    simp
  have hs : size (Params k H) = (Fintype.card H:ℝ)^(k+1) := by
    simp only [Counting.size,Params,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,pow_succ]
  rwa [he,hs,div_mul_eq_mul_div,one_mul]

lemma retained_card (S : H → Prop) {t : ℝ} (h : t ≤ Cube.pr S) :
    t * Fintype.card H ≤ ((univ.filter S).card:ℝ) := by
  rw [Cube.pr_num,le_div_iff₀ (size_pos _)] at h
  exact h

theorem metric_on (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Module ℚ V] (A : Finset H) (E : Finset (Params k H))
      (q : ↥A → V) (d : ℕ) (K : ℝ) (M B : ℕ) (P : Fin d → V)
      (cost : V → ℝ≥0∞) (D : ℝ≥0∞), 2 ≤ K → 1 ≤ M → 1 ≤ B →
      (Fintype.card H:ℝ)^(k+1)/K ≤ E.card → (univ.image q).card ≤ M →
      cost 0 = 0 → (∀ x, cost (-x) = cost x) →
      (∀ x y, cost (x+y) ≤ cost x + cost y) →
      (∀ c : ℚ, c ≠ 0 → ∀ x, cost (c • x) = cost x) →
      ∀ hi : ∀ c ∈ E, ∀ w : Word k, slot w c ∈ A,
      (∀ c (hc : c ∈ E), ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ B) ∧
        cost ((∑ w : Word k, ((-1:ℤ)^(k-w.card)) • q ⟨slot w c,hi c hc w⟩) -
          ∑ i, z i • P i) ≤ D) →
      ∃ (S : Finset H) (hS : S ⊆ A) (r N : ℕ) (U : Fin r → V),
        1/K^C * Fintype.card H ≤ (S.card:ℝ) ∧
        (r:ℝ) ≤ (2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C ∧ 1 ≤ N ∧
        (N:ℝ) ≤ (2:ℝ)^((2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C) ∧
        (∀ i, (∃ y : ↥A, q y = U i) ∨ ∃ j, P j = U i) ∧
        ∀ x (hx : x ∈ S), ∃ z : Fin r → ℤ,
          (∀ i, |(z i:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C)) ∧
          cost (q ⟨x,hS hx⟩ - ∑ i, z i • ((N:ℚ)⁻¹ • U i)) ≤
            ENNReal.ofReal ((2+d+Real.logb 2 (2*(B:ℝ)*M*K))^C)*D := by
  obtain ⟨C,hC,h⟩ := metric k hk
  refine ⟨C,hC,?_⟩
  intro H V _ _ _ _ A E q d K M B P cost D hK hM hB hE hq hzero hneg hadd hsmul hi he
  let f (x : H) := if hx : x ∈ A then q ⟨x,hx⟩ else 0
  have hf (x : H) (hx : x ∈ A) : f x = q ⟨x,hx⟩ := dif_pos hx
  have ha : symbols (fun x => x ∈ A) f ≤ M := by
    refine le_trans (card_le_card ?_) hq
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hx' : x ∈ A := by simpa using hx
    exact mem_image.mpr ⟨⟨x,hx'⟩,mem_univ _,(hf x hx').symm⟩
  have ht (c : Params k H) (hc : c ∈ E) : ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧
      cost (forwardAlt (fun w => f (slot w c)) - ∑ i, z i • P i) ≤ D := by
    obtain ⟨z,hz,heq⟩ := he c hc
    refine ⟨z,fun i => ?_,?_⟩
    · rw [int_abs]; exact Nat.cast_le.mpr (hz i)
    have hslot : (fun w => f (slot w c)) = (fun w => q ⟨slot w c,hi c hc w⟩) :=
      funext fun w => hf _ (hi c hc w)
    rw [hslot]
    exact heq
  obtain ⟨S,r,N,U,hS,hρ,hr,hN,hw,hU,hfit⟩ := h (fun x => x ∈ A) (fun c => c ∈ E)
    f d K M B P cost D hK (by exact_mod_cast hM) (by exact_mod_cast hB)
    hi (family_pr E hE) (Nat.cast_le.mpr ha) hzero hneg hadd hsmul ht
  refine ⟨univ.filter S,fun _ hx => hS _ (mem_filter.mp hx).2,r,N,U,retained_card S hρ,
    hr,hN,hw,?_,?_⟩
  · intro i
    rcases hU i with ⟨x,hx,heq⟩|hp
    · exact .inl ⟨⟨x,hx⟩,(hf x hx).symm.trans heq⟩
    exact .inr hp
  intro x hx
  have hs := (mem_filter.mp hx).2
  rw [← hf x (hS x hs)]
  exact hfit x hs

#print axioms metric
#print axioms metric_on
end Cyclic.Orders.Companion
end
