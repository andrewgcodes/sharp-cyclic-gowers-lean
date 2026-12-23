import OrdersPolarSmall
import OrdersPolarGenuine

/-! Read each retained angle on the genuine
translated cubes. Its congruence uses the actual enlarged
visible lifts and a single tuple of increments. -/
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


def pointOn (G : MeasuredGraph f A B C L t) (h : X p 3)
    (j : Fin (copiesDiag 3)) (w : Word 3) :=
  node G.u G.v (commonSlope 3) h j w

def cut (h : X p 3) (j : Fin (copiesDiag 3)) (w : Word 3) : ℝ :=
  (G.H s).C.θ (pointOn G h j w (left s)) (pointOn G h j w (right s)) a

def xSteps (h : X p 3) := fun i =>
  step G.u G.v (commonSlope 3) (left s) (G.H s).C.X (h i)

def ySteps (h : X p 3) := fun i =>
  step G.u G.v (commonSlope 3) (right s) (G.H s).C.V (h i)

lemma pointOn_used (hh : G.T h) (j : Fin (copiesDiag 3)) (w : Word 3) :
    shadow G.D s (pointOn G h j w (left s)) (pointOn G h j w (right s)) :=
  support_pair s (z:=pointOn G h j w) (G.mask h hh w j)

lemma cut_bound (hh : G.T h) (j : Fin (copiesDiag 3)) (w : Word 3) :
    |cut G s a h j w| ≤ 1/20000 :=
  (G.H s).C.centered _ _ (pointOn_used G s hh j w) a

lemma cut_congr (hh : G.T h) (j : Fin (copiesDiag 3)) (w : Word 3) :
    ∃ z : ℤ, cut G s a h j w - ((G.H s).C.Q a).eval
      (aff ((G.H s).C.X (G.u (left s) + G.v j)) (xSteps G s h) w)
      (aff ((G.H s).C.V (G.u (right s) + G.v j)) (ySteps G s h) w) = z := by
  have ha := G.mask h hh
  have hx := vertex_law (from_left (E:=G.D) (i:=s) (G.H s).C.frX) ha j w
  have hy := vertex_law (from_right (E:=G.D) (i:=s) (G.H s).C.frV) ha j w
  have he := (G.H s).C.congr _ _ (pointOn_used G s hh j w) a
  unfold node at hx hy
  rw [hx,hy] at he
  exact he

#print axioms pointOn_used
#print axioms cut_bound
#print axioms cut_congr

end Cyclic.Orders.Joint.Polarize
end
