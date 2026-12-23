import OrdersPaperMetrics

/-! The signed coordinate presentation uses the same Lie group,
filtration and lattice. Both quotient distances are unchanged. -/
noncomputable section
namespace Cyclic.Orders.Nil
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {d : ℕ}

namespace Model
variable (G : Model d)

def small (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

lemma small_of_num {n : ℤ} (h : n.natAbs ≤ 1) : small (n:ℝ) := by
  rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl|rfl|rfl <;> norm_num [small]

lemma small_of_rat {x : ℝ} (h : RatHeight 1 x) : small x := by
  obtain ⟨q,rfl,hn,hd⟩ := h
  have hq : q.den = 1 := le_antisymm hd (Nat.one_le_iff_ne_zero.mpr q.den_ne_zero)
  have he : (q:ℝ) = q.num := by rw [Rat.cast_def,hq]; simp
  rw [he]
  exact small_of_num hn

structure PaperPresentation : Prop where
  adapted : ∀ x n, G.paperChart x ∈ G.filtration n ↔ ∀ i, G.w i < n → x i = 0
  integer : ∀ x, G.paperChart x ∈ G.lattice ↔ integral x
  ordered : ∀ x : Vec d, (List.ofFn (fun i => G.paperAxis i (Multiplicative.ofAdd (x i)))).prod =
    G.paperChart x
  tangent : ∀ i, HasDerivAt
    (fun t : ℝ => G.ofVec.symm (G.paperAxis i (Multiplicative.ofAdd t)))
    (show Vec d from G.paperBasis i) 0
  bracket : ∀ i j k, small (G.paperBasis.repr ⁅G.paperBasis i,G.paperBasis j⁆ k)
  comm : ∀ i j k, small (G.paperChart.symm (paperComm (G.paperAxis i (Multiplicative.ofAdd 1))
    (G.paperAxis j (Multiplicative.ofAdd 1))) k)
  chain : ∀ x y, Paper.chain G.lattice G.paperChart.symm x y =
    Dist.dist (QuotientGroup.mk x : G.Space) (QuotientGroup.mk y)
  word : ∀ x y, Paper.word G.lattice G.paperAxis x y =
    G.qword (QuotientGroup.mk x) (QuotientGroup.mk y)

theorem paper_presentation (h : G.Realized) : G.PaperPresentation := by
  refine ⟨G.paper_adapted,G.paper_lattice,G.paperChart_prod,G.paperAxis_deriv,
    fun i j k => small_of_rat (((G.paper_rationality 1).mp
      ((G.rationality_iff 1).mpr h.lie_height)) i j k),?_,G.paper_chain,G.paper_word⟩
  intro i j k
  have hp : G.PresentationHeight 1 := (G.presentation_iff _).mpr (by simpa using h.group_height)
  obtain ⟨n,he,hn⟩ := (G.paper_height _).mp hp i j k
  rw [he]
  apply small_of_num
  have hi : |n| ≤ 1 := by exact_mod_cast hn
  have := abs_le.mp hi
  omega

def PaperLipschitz (L : ℝ≥0) (F : G.Space → ℂ) : Prop :=
  ∀ x y : G.Point, ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
    (L:ℝ) * Paper.chain G.lattice G.paperChart.symm x y ∧
    ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
      (L:ℝ) * Paper.word G.lattice G.paperAxis x y

theorem conjugate {L : ℝ≥0} {F : G.Space → ℂ} (h : LipschitzWith L F) :
    G.PaperLipschitz L (fun x => conj (F x)) := by
  intro x y
  rw [G.paper_chain,G.paper_word,← dist_eq_norm_sub,Complex.dist_conj_conj]
  have he := h.dist_le_mul (QuotientGroup.mk x) (QuotientGroup.mk y)
  exact ⟨he,he.trans (mul_le_mul_of_nonneg_left (G.qword_compare _ _).1 L.coe_nonneg)⟩

#print axioms paper_presentation
#print axioms conjugate
end Model
end Cyclic.Orders.Nil
end
