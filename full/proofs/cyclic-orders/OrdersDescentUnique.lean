import OrdersNetworkHaarDefs
import CoordLift

/-! A projected cube of dimension greater than the step is determined
by all but one of its vertices, whichever vertex is omitted. -/
noncomputable section
namespace Cyclic.Orders.Nil.Corner
open Finset
set_option autoImplicit false
variable {a d k : ℕ}

lemma integral_vertex {f : Vertex a → ℝ} (hf : BoolPoly k f) (hk : k < a)
    (v : Vertex a) (hi : ∀ t, t ≠ v → ∃ z : ℤ, f t = z) : ∃ z : ℤ, f v = z := by
  let s := (univ : Finset (Vertex a)).erase v
  have hs : ∀ t ∈ s, ∃ z : ℤ, f t = z := fun t ht => hi t (mem_erase.mp ht).1
  choose! z hz using hs
  let b : ℤ := -∑ t ∈ s, (-1 : ℤ)^(a+t.card) * z t
  have he : (-1 : ℝ)^(a+v.card) * f v = b := by
    unfold b
    rw [Int.cast_neg, Int.cast_sum, eq_neg_iff_add_eq_zero]
    have hr : ∑ t ∈ s, (((-1 : ℤ)^(a+t.card) * z t : ℤ) : ℝ) =
        ∑ t ∈ s, (-1 : ℝ)^(a+t.card) * f t :=
      sum_congr rfl fun t ht => by simp [hz t ht]
    rw [hr]
    have ha := hf.alternating hk
    rw [← add_sum_erase _ _ (mem_univ v)] at ha
    exact ha
  refine ⟨(-1 : ℤ)^(a+v.card) * b, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← he, ← mul_assoc, ← mul_pow]
  simp

theorem unique_at (G : Model d) (ha : G.step < a) (v : Vertex a) {x y : G.cubes a}
    (he : ∀ t, t ≠ v → x.val t = y.val t) : x = y := by
  obtain ⟨f,hf,hx⟩ := x.property
  obtain ⟨g,hg,hy⟩ := y.property
  apply Subtype.ext
  funext t
  by_cases ht : t = v
  · subst t
    rw [← hx,← hy,G.project_eq]
    intro i
    apply integral_vertex ((hf.inv.mul hg).boolPoly i) ((G.degree i).trans_lt ha)
    intro w hw
    exact (G.project_eq.mp ((hx w).trans ((he w hw).trans (hy w).symm))) i
  · exact he t ht

theorem unique (G : Model d) {x y : G.cubes (G.step+1)}
    (he : ∀ t, t ≠ ∅ → x.val t = y.val t) : x = y :=
  unique_at G (Nat.lt_succ_self _) ∅ he

#print axioms unique_at
#print axioms unique
end Cyclic.Orders.Nil.Corner
end
