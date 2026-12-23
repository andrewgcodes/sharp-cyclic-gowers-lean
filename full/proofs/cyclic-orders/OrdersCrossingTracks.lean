import OrdersCrossingTurn

/-! Each update removes one coordinate agreement from
the comparison of the full test. Public entries remain
comparable without any coordinate agreement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)
variable {T N B k : ℕ} {δ ε : ℝ}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable [Fact (Nat.Prime p)] [NeZero T] [NeZero N]


def TestList.tracks (L : TestList p r I) (k : ℕ) (δ : ℝ) (v w : X p (r+1)) :=
  L.close δ v w ∧ (agrees k v w → ‖L.test v - L.test w‖ ≤ δ)

omit [Fact (Nat.Prime p)] [Nonempty I] in
lemma TestList.start_tracks (L : TestList p r I) {x y : X p (r+1)}
    (hδ : 0 ≤ δ) (he : L.close δ x y) : L.tracks r δ x y :=
  ⟨he,fun h => L.close_test hδ h he⟩

omit [Fact (Nat.Prime p)] [Nonempty I] in
lemma TestList.end_tracks (L : TestList p r I) {x y : X p (r+1)}
    (he : L.tracks 0 δ x y) : ‖L.test x - L.test y‖ ≤ δ :=
  he.2 (fun _ hi => absurd hi (Nat.not_lt_zero _))

theorem TestList.turn_tracks (L : TestList p (r+1) I) (hδ : 0 ≤ δ)
    (he : ∀ a : Call T N, L.tracks (k+1) δ (callAt d q a v) (callAt d q a w)) :
    (L.turn T N B d q).tracks k ((32*B+12)*δ) v w := by
  have hc := L.turn_close (B:=B) (fun a => (he a).1)
  constructor
  · intro i
    refine (hc i).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α:=ℝ) B; linarith) hδ
  · intro hv
    exact L.turn_change hδ (fun a => (he a).1)
      (fun a => (he (.inr a)).2 (mixture_agrees hv d a))

#print axioms TestList.start_tracks
#print axioms TestList.end_tracks
#print axioms TestList.turn_tracks

end Cyclic.Orders.Joint.Crossing
end
