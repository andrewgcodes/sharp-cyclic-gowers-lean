import OrdersPolarMoving

/-! An actual centered pair has zero third difference
on every translated cube. The remaining single-coordinate
factor has the same increments on all copies. -/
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
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)


lemma cut_third (hh : G.T h) (j : Fin (copiesDiag 3)) :
    third (cut G s a h j) = 0 := by
  rw [third_rect,sub_eq_zero]
  exact invariant G s a hh j j (by decide) (by decide) (by decide)

def motion (h : X p 3) (i : Fin 3) :=
  M (step G.u G.v (commonSlope 3) s G.S.X (h i))

lemma slot_law (hh : G.T h) (j : Fin (copiesDiag 3)) (w : Word 3) :
    M (G.S.X (pointOn G h j w s)) =
      affineSlot (M (G.S.X (G.u s + G.v j))) (motion G s M h) w := by
  have hf : Freiman (usedAt (G.D ∘ (toSteps p).symm) s) G.S.X :=
    from_sheet G.ordinary s none
  rw [pointOn,vertex_law hf (G.mask h hh),map_add,map_sum]
  rfl

lemma motion_six (h : X p 3) (i : Fin 3) :
    -(motion G s M h i) = M (rescale G G.S.X s (h i))/6 := by
  rw [motion,rescale,map_smul,smul_eq_mul]
  ring

#print axioms cut_third
#print axioms slot_law
#print axioms motion_six

end Cyclic.Orders.Joint.Polarize
end
