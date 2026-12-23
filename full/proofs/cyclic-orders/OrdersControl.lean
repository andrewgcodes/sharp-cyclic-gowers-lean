import OrdersControlRank
import OrdersDenom
import OrdersShort

/-!
# Rational rank on the support of a slot

The constants here are uniform in the group, the target vector space,
the input law and the number of distinct values of the labels. A single
high-trace pair bounds the dimension of the simultaneous whitening, so
the proof gives the rank bound for every slot.
-/
noncomputable section
namespace Cyclic.Orders
open Geometric
open scoped RealInnerProductSpace
set_option autoImplicit false

theorem geometric_all (m : ℕ) (hm : 2 ≤ m) (c : Fin m → ℚ) (hc : ∀ i, c i ≠ 0)
    (α : ℝ) (ha : 1/2 < α) (hb : α < 1) (C₀ : ℕ) (_hC : 1 ≤ C₀) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω H V : Type}
      [Fintype Ω] [Nonempty Ω] [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V) (B : H → H → Prop) {L R₀ : ℕ},
      ν.KL (Law.unif Ω) ≤ (C₀:ℝ)*n →
      (∀ i j, i ≠ j → (Law.unif Ω).map (fun ω => (X i ω,X j ω-X i ω)) = Law.unif (H × H)) →
      Contract ν X α → (∀ ω, 0 < ν.mass ω → ∑ i, c i • q (X i ω) = 0) →
      L ≤ 2^(C₀*n) → R₀ ≤ C₀*n^C₀ → DiffList q B L R₀ →
      (∀ ω, 0 < ν.mass ω → ∀ i j, i ≠ j → B (X j ω-X i ω) (X i ω)) →
      ∀ i, On q (fun x => 0 < (ν.map (X i)).mass x) (C*n^C) := by
  obtain ⟨K,b,hK,_,hs⟩ := scalar_bounds hm c hc ha hb
  obtain ⟨A,hA,hbudget⟩ := entropy_budget C₀ (chance_pos ha hK)
  obtain ⟨C,hC,hpoly⟩ := poly_bound C₀ b K (show 0 ≤ A + 3*C₀ by positivity) (gap_pos ha)
  refine ⟨C,hC,?_⟩
  intro n hn Ω H V _ _ _ _ _ _ ν X q B L R₀ hkl hu hcontract he hl hr hdiff hB
  obtain ⟨R,Z,hw⟩ := whiten ν X q
  have hz : Bounds ν X Z K b := by
    intro v hv
    exact hs ν X (fun i x => ⟪v,Z i x⟫) hcontract (hw.probe v hv).le
      (fun ω hω => hw.rel c he ω hω v)
  have hle := hpoly hn hr (rank_inequality hm ha hb hK hA hn hl hr
    (hbudget hn _ hkl) hu hcontract hw hz hdiff hB)
  intro i
  obtain ⟨W,hfin,hW,hsupp⟩ := hw.rank i
  exact ⟨W,hfin,hW.trans hle,hsupp⟩

theorem geometric (m : ℕ) (hm : 2 ≤ m) (c : Fin m → ℚ) (hc : ∀ i, c i ≠ 0)
    (α : ℝ) (ha : 1/2 < α) (hb : α < 1) (C₀ : ℕ) (hC : 1 ≤ C₀) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω H V : Type}
      [Fintype Ω] [Nonempty Ω] [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V) (B : H → H → Prop) {L R₀ : ℕ},
      ν.KL (Law.unif Ω) ≤ (C₀:ℝ)*n →
      (∀ i j, i ≠ j → (Law.unif Ω).map (fun ω => (X i ω,X j ω-X i ω)) = Law.unif (H × H)) →
      Contract ν X α → (∀ ω, 0 < ν.mass ω → ∑ i, c i • q (X i ω) = 0) →
      L ≤ 2^(C₀*n) → R₀ ≤ C₀*n^C₀ → DiffList q B L R₀ →
      (∀ ω, 0 < ν.mass ω → ∀ i j, i ≠ j → B (X j ω-X i ω) (X i ω)) →
      ∃ i, On q (fun x => 0 < (ν.map (X i)).mass x) (C*n^C) := by
  obtain ⟨C,hC',h⟩ := geometric_all m hm c hc α ha hb C₀ hC
  refine ⟨C,hC',?_⟩
  intro n hn Ω H V _ _ _ _ _ _ ν X q B L R₀ hkl hu hcontract he hl hr hdiff hB
  exact ⟨⟨0,by omega⟩,h hn ν X q B hkl hu hcontract he hl hr hdiff hB _⟩

#print axioms geometric_all
#print axioms geometric
end Cyclic.Orders
