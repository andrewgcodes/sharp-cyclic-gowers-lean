import OrdersShearDifference

/-! Translations by integral shifts preserve integer
coefficients. This applies to all multilinear terms,
including those absent from the proper group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}
open ArrayLift (Whole)


def IsGrid (t : Shifts k r) : Prop := ∀ j i, Whole (t j i)

def IsIntegral (P : Coefficients k r) : Prop := ∀ a, Whole (P a)

lemma whole_neg {x : ℝ} (h : Whole x) : Whole (-x) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by rw [Int.cast_neg,hz]⟩

lemma IsGrid.neg (h : IsGrid t) : IsGrid (-t) :=
  fun j i => whole_neg (h j i)

lemma IsIntegral.neg (h : IsIntegral P) : IsIntegral (-P) :=
  fun a => whole_neg (h a)

lemma IsIntegral.sum (hp : IsIntegral P) (hq : IsIntegral Q) : IsIntegral (P+Q) :=
  fun a => (hp a).add (hq a)

lemma piece_whole {u : Fin r → ℝ} (hu : ∀ i, Whole (u i)) (x y : Option (Fin r)) :
    Whole (piece u x y) := by
  have h1 : Whole 1 := ⟨1,by simp⟩
  cases x with
  | none =>
    cases y
    · exact h1
    exact Whole.zero
  | some i =>
    cases y with
    | none => exact hu i
    | some j =>
      rw [piece]
      split
      · exact h1
      exact Whole.zero

lemma entry_whole (h : IsGrid t) (a b : Address k r) : Whole (entry t a b) := by
  choose z hz using fun j => piece_whole (h j) (a j) (b j)
  exact ⟨∏ j, z j,by simp only [entry,hz,Int.cast_prod]⟩

theorem IsIntegral.shifted (hp : IsIntegral P) (ht : IsGrid t) : IsIntegral (shift t P) :=
  fun b => Whole.sum univ (fun a => (hp a).mul (entry_whole ht a b))

#print axioms whole_neg
#print axioms IsGrid.neg
#print axioms IsIntegral.neg
#print axioms IsIntegral.sum
#print axioms piece_whole
#print axioms entry_whole
#print axioms IsIntegral.shifted

end Cyclic.Orders.Joint.Shear
end
