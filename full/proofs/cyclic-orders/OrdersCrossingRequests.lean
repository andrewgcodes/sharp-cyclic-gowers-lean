import OrdersCrossingCalls

/-! Relate the list of calls to the two estimates used by
the coefficient comparison. The previous private test
is needed only for the sampled pairs of rows. -/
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
variable [Fact (Nat.Prime p)]
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}


omit [Nonempty I] in
lemma TestList.call_column (L : TestList p (r+1) I)
    (he : ∀ a : Call T N, L.close δ (callAt d q a v) (callAt d q a w))
    (s : ColumnSite N) (i : I × I) :
    ‖columns (L.slices (rest v)) (lastStep v) d.2.2.1 i (location d q v s) -
      columns (L.slices (rest w)) (lastStep w) d.2.2.1 i (location d q w s)‖ ≤ δ+δ := by
  have hh (b : Bool) (j : I) := he (.inl (s,b)) j
  have h₁ := hh true i.1
  have h₂ := hh false i.2
  simp only [callAt,TestList.old_entry,if_true,Bool.false_eq_true,if_false] at h₁ h₂
  exact paired_change (L.slices_unit (rest v) i.2 _ _)
    (L.slices_unit (rest w) i.1 _ _) h₁ h₂

omit [Nonempty I] in
lemma TestList.call_rows (L : TestList p (r+1) I)
    (he : ∀ a : MixtureSite T N, ‖L.test (mixtureAt d a v) - L.test (mixtureAt d a w)‖ ≤ ε) :
    rowsClose T N d (blend (L.slices (rest v)) (L.privateAt (rest v)))
      (blend (L.slices (rest w)) (L.privateAt (rest w))) (lastStep v) (lastStep w) ε := by
  intro l a
  have h₁ := he (l,a,true)
  have h₂ := he (l,a,false)
  simp only [mixtureAt,if_true,Bool.false_eq_true,if_false,TestList.old_test] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms TestList.call_column
#print axioms TestList.call_rows

end Cyclic.Orders.Joint.Crossing
end
