import OrdersDescentQualitativeBlock

/-! Equivalence between a qualitative inverse statement on ordinary
integer curves and the finite periodic menu. The proof requires no
quantitative inverse or regularity input. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Regular
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s : ℕ}

/-- One common finite menu and length threshold for every input entry.
The block approximation itself works for any nonzero modulus. -/
theorem menu_block (T : Finset (Entry s)) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Entry s), ∀ {p : ℕ} [NeZero p], 4/(ε/3) ≤ (p:ℝ) →
      ∀ A ∈ T, ∀ {u : ℤ → Vec A.dim}, A.model.Curve u →
        ∃ B ∈ S, ∃ g : Cycle B.model p, (𝔼 x, ‖A.block u x - B.term g x‖) ≤ ε := by
  choose S hS using fun A : Entry s => A.block_cover he
  refine ⟨T.biUnion S,?_⟩
  intro p _ hp A hA u hu
  obtain ⟨B,hB,g,hg⟩ := hS A hp hu
  exact ⟨B,mem_biUnion.mpr ⟨A,hA,hB⟩,g,hg⟩

lemma block_correlation {X : Type} [Fintype X] {f g h : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖correlation f g‖ - ‖correlation f h‖ ≤ 𝔼 x, ‖g x - h x‖ := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [correlation,correlation,← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
  intro x _
  rw [← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf x)

theorem Qualitative.weak (h : Qualitative s) : Weak s := by
  intro δ hd hu
  obtain ⟨η,T,P,he,H⟩ := h δ hd hu
  obtain ⟨S,hS⟩ := menu_block T (half_pos he)
  refine ⟨η/2,S,max P ⌈4/(η/2/3)⌉₊,half_pos he,?_⟩
  intro p _ hp hP f hf hU
  obtain ⟨A,hA,u,hu,hc⟩ := H p hp (max_le_iff.mp hP).1 f hf hU
  obtain ⟨B,hB,g,hg⟩ := hS (p := p) (Nat.ceil_le.mp (max_le_iff.mp hP).2) A hA hu
  exact ⟨B,hB,g,by linarith only [hc,(block_correlation hf).trans hg]⟩

theorem qualitative_iff_weak (s : ℕ) : Qualitative s ↔ Weak s :=
  ⟨Qualitative.weak,Weak.qualitative⟩

#print axioms menu_block
#print axioms Qualitative.weak
#print axioms qualitative_iff_weak
end Cyclic.Orders.Nil.Balance
end
