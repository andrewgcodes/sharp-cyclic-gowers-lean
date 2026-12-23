import OrdersCrossingRequests

/-! The public part of a pivot exchange uses two entries
per output. All other comparisons use the preceding test
only at the prescribed sample arguments. -/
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


def TestList.turn (L : TestList p (r+1) I) (T N B : ℕ) [NeZero T] [NeZero N]
    (d : Draw p) (q : ZMod p) :=
  L.move (finRotate (r+1)).symm T N B d q

lemma TestList.turn_close (L : TestList p (r+1) I)
    (he : ∀ a : Call T N, L.close δ (callAt d q a v) (callAt d q a w)) :
    (L.turn T N B d q).close (δ+δ) v w :=
  fun i => L.call_column he none i

set_option maxHeartbeats 800000 in
lemma TestList.turn_coeff (L : TestList p (r+1) I) (hδ : 0 ≤ δ)
    (he : ∀ a : Call T N, L.close δ (callAt d q a v) (callAt d q a w))
    (ht : ∀ a : MixtureSite T N, ‖L.test (mixtureAt d a v) - L.test (mixtureAt d a w)‖ ≤ δ) :
    (∑ i, ‖(L.turn T N B d q).coeff (Fin.tail v) i -
      (L.turn T N B d q).coeff (Fin.tail w) i‖) ≤
      2*(4*B+1)*((δ+δ)+(δ+δ)) + (δ+δ) := by
  exact next_coeff_change (B:=B) (q:=q) (L.slices_unit (rest v)) (L.slices_mass (rest v))
    (L.slices_unit (rest w)) (L.slices_mass (rest w)) (add_nonneg hδ hδ) hδ
    (L.call_column he (some none)) (fun i l => L.call_column he (some (some l)) i)
    (L.call_rows ht)

theorem TestList.turn_change (L : TestList p (r+1) I) (hδ : 0 ≤ δ)
    (he : ∀ a : Call T N, L.close δ (callAt d q a v) (callAt d q a w))
    (ht : ∀ a : MixtureSite T N, ‖L.test (mixtureAt d a v) - L.test (mixtureAt d a w)‖ ≤ δ) :
    ‖(L.turn T N B d q).test v - (L.turn T N B d q).test w‖ ≤ (32*B+12)*δ := by
  let U := L.turn T N B d q
  have h := combination_change (z:=U.entry v) (w:=U.entry w) (U.mass (Fin.tail w))
    (fun i => U.unit (Fin.tail v) i (v 0)) (L.turn_coeff (B:=B) hδ he ht)
    (add_nonneg hδ hδ) (L.turn_close (B:=B) he)
  refine h.trans_eq ?_
  ring

#print axioms TestList.turn_close
#print axioms TestList.turn_coeff
#print axioms TestList.turn_change

end Cyclic.Orders.Joint.Crossing
end
