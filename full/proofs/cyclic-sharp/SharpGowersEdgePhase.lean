import SharpGowersEdge
import CoordPoly

/-! A phase polynomial of degree at most two has affine phase ratios on
each pair of opposite faces. This is the condition required after slicing. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ}

theorem mono_insert_of_notMem {i : Fin 4} {s : Corner4} (hi : i ∉ s) (v : Corner4) :
    Coord.mono s (insert i v) = Coord.mono s v := by
  have he : s ⊆ insert i v ↔ s ⊆ v := by
    constructor
    · intro h j hj
      exact (mem_insert.mp (h hj)).resolve_left (by rintro rfl; contradiction)
    · exact fun h => h.trans (subset_insert _ _)
  simp only [Coord.mono,he]

theorem mono_diff (s : Corner4) (hs : s.card ≤ 2) (i : Fin 4) (w : Corner)
    (j k : Fin 3) (hjk : j ≠ k) :
    let D := fun t => Coord.mono s (low i t) - Coord.mono s (high i t)
    D w + D (insert j (insert k w)) = D (insert j w) + D (insert k w) := by
  let D := fun t => Coord.mono s (low i t) - Coord.mono s (high i t)
  change D w + D (insert j (insert k w)) = D (insert j w) + D (insert k w)
  have he {l : Fin 3} (h : i.succAbove l ∉ s) (t : Corner) : D (insert l t) = D t := by
    unfold D
    rw [low_insert,high_insert,mono_insert_of_notMem h, mono_insert_of_notMem h]
  by_cases hi : i ∈ s
  · by_cases hj : i.succAbove j ∈ s
    · have hk : i.succAbove k ∉ s := by
        intro hk
        have hsub : ({i, i.succAbove j, i.succAbove k} : Finset (Fin 4)) ⊆ s := by
          intro l hl
          simp only [mem_insert,mem_singleton] at hl
          rcases hl with rfl|rfl|rfl <;> assumption
        have hcard := (card_le_card hsub).trans hs
        have hne := Fin.succAbove_right_injective (p := i) |>.ne hjk
        simp [hne,(i.succAbove_ne j).symm,(i.succAbove_ne k).symm] at hcard
      rw [insert_comm j k,he hk,he hk,add_comm]
    · rw [he hj,he hj]
  · simp only [D,high,mono_insert_of_notMem hi,sub_self]

theorem quadratic_diff {f : Corner4 → ℝ} (hf : Coord.BoolPoly 2 f)
    (i : Fin 4) (w : Corner) (j k : Fin 3) (hjk : j ≠ k) :
    let D := fun t => f (low i t) - f (high i t)
    D w + D (insert j (insert k w)) = D (insert j w) + D (insert k w) := by
  induction hf with
  | term s hs r =>
    simp only [← mul_sub, ← mul_add]
    exact congrArg (r * ·) (mono_diff s hs i w j k hjk)
  | add hf hg ih il =>
    dsimp only at ih il ⊢
    linarith only [ih,il]

theorem ratios_of_degree {θ : Phases4 d} (h : ∀ n : Z d, ∃ f : Corner4 → ℝ,
    Coord.BoolPoly 2 f ∧ ∀ w, θ w n = Gowers.e (f w)) : phaseRatios θ := by
  intro i w j k n hjk
  obtain ⟨f,hf,he⟩ := h n
  have hr (a b : Corner4) : θ a n * conj (θ b n) = Gowers.e (f a - f b) := by
    rw [he,he,← Gowers.e_neg,← phase_add,sub_eq_add_neg]
  dsimp only
  rw [hr,hr,hr,hr,← phase_add,← phase_add,quadratic_diff hf i w j k hjk]

theorem quadratic_of_degree {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d}
    {F : Family4 d} (hc : ∀ w, Conditions (M w) (B w) (θ w) (F w))
    (hm : affine4 M) (hb : affine4 B)
    (h : ∀ n : Z d, ∃ f : Corner4 → ℝ, Coord.BoolPoly 2 f ∧ ∀ w, θ w n = Gowers.e (f w)) :
    QuadraticJoint M B θ F := ⟨hc,hm,hb,ratios_of_degree h⟩

#print axioms ratios_of_degree
#print axioms quadratic_of_degree
end Cyclic.Sharp.Twist
