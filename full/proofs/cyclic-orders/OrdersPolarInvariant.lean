import OrdersPolarPair

/-! Every translated copy has the same mixed
difference, including at a shifted base corner. The small
representative removes the integer ambiguity. -/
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


def mixedAt (h : X p 3) (i k : Fin 3) :=
  cross ((G.H s).C.Q a) (xSteps G s h) (ySteps G s h) i k

lemma mixed_integer (hh : G.T h) (j : Fin (copiesDiag 3)) (hi : i ∉ w)
    (hk : k ∉ w) (he : i ≠ k) :
    ∃ z : ℤ, rect (cut G s a h j) w i k - mixedAt G s a h i k = z :=
  congr_rect _ _ _ _ _ _ (cut_congr G s a hh j) hi hk he

theorem invariant (hh : G.T h) (j j' : Fin (copiesDiag 3)) (hi : i ∉ w)
    (hk : k ∉ w) (he : i ≠ k) :
    rect (cut G s a h j) w i k = rect (cut G s a h j') ∅ i k :=
  small_unique (rect_bound (cut_bound G s a hh j) _ _ _)
    (rect_bound (cut_bound G s a hh j') _ _ _)
    (mixed_integer G s a hh j hi hk he)
    (mixed_integer G s a hh j' (notMem_empty _) (notMem_empty _) he)

#print axioms mixed_integer
#print axioms invariant

end Cyclic.Orders.Joint.Polarize
end
