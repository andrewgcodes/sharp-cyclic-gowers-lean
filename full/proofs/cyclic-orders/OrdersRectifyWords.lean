import OrdersRectify
import OrdersBracketNearFourGrid

/-! Convert a bound on differences of equal-tag coordinates
into a common scaled estimate on each axis. All words are made
from marked differences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open NearFour (Vec Formal)
open NearFour.ShortGrid (combine Coeff)
variable {p r K : ℕ} [NeZero p] {I : Type}

def restrict (S : Finset (ZMod p)) (tag : ZMod p → I) (x : ZMod p) : I ⊕ ZMod p :=
  if x ∈ S then .inl (tag x) else .inr x

omit [NeZero p] in
lemma restrict_eq {S : Finset (ZMod p)} {tag : ZMod p → I} {x y : ZMod p}
    (h : restrict S tag x = restrict S tag y) :
    x = y ∨ x ∈ S ∧ y ∈ S ∧ tag x = tag y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [restrict,hx,hy] at h ⊢ <;> simp [h]

omit [NormedSpace ℝ E] in
theorem read_word {S : Finset (ZMod p)} {tag : ZMod p → I} {f : ZMod p → G}
    (hR : 0 ≤ R) (h : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → Close π R (f x-f y))
    (w : Formal (ZMod p)) (hw : w.Valid (restrict S tag)) :
    Close π (w.length*R) (w.eval f) := by
  have H (z : ZMod p × ZMod p) : ∃ v : E, ‖v‖ ≤ R ∧
      w z • π v = w z • (f z.1-f z.2) := by
    by_cases hz : w z = 0
    · exact ⟨0,by simpa using hR,by simp [hz]⟩
    rcases restrict_eq (hw _ _ hz) with he|⟨h₁,h₂,he⟩
    · exact ⟨0,by simpa using hR,by rw [map_zero,he,sub_self]⟩
    obtain ⟨v,hv,hv'⟩ := h _ h₁ _ h₂ he
    exact ⟨v,hv,by rw [hv']⟩
  choose v hv he using H
  refine ⟨∑ z, w z • v z,?_,by simp only [map_sum,map_zsmul,he,Formal.eval]⟩
  rw [Formal.length,Nat.cast_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z _
  apply (norm_zsmul_le _ _).trans
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (hv _) (Nat.cast_nonneg _)

#print axioms read_word
end Cyclic.Orders.Joint.Rectify
end
