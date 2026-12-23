import OrdersCrossingPullback

/-! When the original tail coordinates agree, the private
coefficients are identical. Only the error in the public
entries remains, with no loss from the size of the list. -/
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


def TestList.entry (L : TestList p r I) (v : X p (r+1)) (i : I) :=
  L.table (Fin.tail v) i (v 0)

def TestList.close (L : TestList p r I) (δ : ℝ) (v w : X p (r+1)) :=
  ∀ i, ‖L.entry v i - L.entry w i‖ ≤ δ

omit [Nonempty I] in
lemma TestList.old_entry (L : TestList p (r+1) I) (v : X p (r+2)) (x y : ZMod p) (i : I) :
    L.entry (oldPoint v x y) i = L.slices (rest v) i x y := by
  simp only [TestList.entry,oldPoint,Fin.tail_cons,Fin.cons_zero,TestList.slices]

omit [Nonempty I] in
lemma TestList.old_test (L : TestList p (r+1) I) (v : X p (r+2)) (x y : ZMod p) :
    L.test (oldPoint v x y) = blend (L.slices (rest v)) (L.privateAt (rest v)) x y := by
  rw [← L.slices_eq]
  rfl

omit [Nonempty I] in
theorem TestList.close_test (L : TestList p r I) {v w : X p (r+1)}
    (hδ : 0 ≤ δ) (ha : agrees r v w) (he : L.close δ v w) :
    ‖L.test v - L.test w‖ ≤ δ := by
  have hc : (∑ i, ‖L.coeff (Fin.tail v) i - L.coeff (Fin.tail w) i‖) ≤ 0 := by
    simp [agrees_full ha]
  have hs := combination_change (z:=L.entry v) (w:=L.entry w)
    (L.mass (Fin.tail w)) (fun i => L.unit _ i _) hc hδ he
  rw [zero_add] at hs
  exact hs

#print axioms TestList.old_entry
#print axioms TestList.old_test
#print axioms TestList.close_test

end Cyclic.Orders.Joint.Crossing
end
