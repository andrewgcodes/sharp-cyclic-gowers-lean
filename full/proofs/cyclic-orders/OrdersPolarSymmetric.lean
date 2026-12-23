import OrdersPolarInvariant

/-! Read the common mixed difference from a
single translate. Its arguments are the two actual increments,
and their order is immaterial. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3) (a : Fin (G.H s).C.q)
    {h : X p 3} {w : Word 3} {i k : Fin 3}


def diagonalValue (x : ZMod p) :=
  (G.H s).C.θ
    (G.u (left s)+(G.v (firstCopy 3) + commonSlope 3*x))
    (G.u (right s)+(G.v (firstCopy 3) + commonSlope 3*x)) a

def angular (x y : ZMod p) :=
  36 * (diagonalValue G s a (x+y) - diagonalValue G s a x -
    diagonalValue G s a y + diagonalValue G s a 0)

lemma angular_symm (x y : ZMod p) : angular G s a x y = angular G s a y x := by
  unfold angular
  rw [add_comm x y]
  ring

lemma angular_rect (h : X p 3) (he : i ≠ k) :
    angular G s a (h i) (h k) = 36 * rect (cut G s a h (firstCopy 3)) ∅ i k := by
  have hn : i ∉ insert k (∅ : Word 3) := by simp [he]
  simp only [angular,diagonalValue,rect,cut,pointOn,node,vertex,sum_insert hn,
    sum_insert (notMem_empty _),sum_empty,mul_add,mul_zero,add_zero]

theorem angular_sum (hh : G.T h) (hi : i ∉ w) (hk : k ∉ w) (he : i ≠ k) :
    ∑ j, rect (cut G s a h j) w i k = angular G s a (h i) (h k) := by
  rw [angular_rect G s a h he]
  have hv := fun j => invariant G s a hh j (firstCopy 3) hi hk he
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show copiesDiag 3 = 36 from rfl,Nat.cast_ofNat]

theorem angular_bound (hh : G.T h) (he : i ≠ k) :
    |angular G s a (h i) (h k)| ≤ 72/10000 := by
  rw [angular_rect G s a h he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36)]
  linarith only [rect_bound (cut_bound G s a hh (firstCopy 3)) ∅ i k]

#print axioms angular_symm
#print axioms angular_rect
#print axioms angular_sum
#print axioms angular_bound

end Cyclic.Orders.Joint.Polarize
end
