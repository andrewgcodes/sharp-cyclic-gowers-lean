import OrdersPolarCollect

/-! Use one visible tuple for all three roles,
including the old and enlarged lists for their two other
arguments. Neither the external word nor any raw integer
sides enter its dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open NearFour (Lifts)
open NearFour.Exact (Extends)
open NearFour.PairProof (join_lifts front back front_append back_append)
variable {n d : ℕ}


open Response (MeasuredGraph)
open Response.Refine (left right)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t)

def family (i : Fin 3) : Fin 7 → ListData p :=
  ![⟨_,rescale G G.S.X i⟩,
    ⟨_,rescale G (G.S.old i).X (left i)⟩,⟨_,rescale G (G.S.old i).Y (right i)⟩,
    ⟨_,rescale G (G.S.slope i).lower.X (left i)⟩,
    ⟨_,rescale G (G.S.slope i).lower.Y (right i)⟩,
    ⟨_,rescale G (G.H i).C.X (left i)⟩,⟨_,rescale G (G.H i).C.V (right i)⟩]

lemma rescale_lift (hp : 3 < p) {Z : ZMod p → Vec d} (hz : Lifts n Z) (i : Fin 3) :
    Lifts (2*n+4) (rescale G Z i) := by
  have he : rescale G Z i = liftedStep Z (G.u i+G.v (firstCopy 3)) (commonSlope 3) := by
    funext x
    simp only [rescale,step,liftedStep,add_assoc]
  rw [he]
  exact lifted_positions hp hz _

lemma family_lifts (hp : 3 < p) (hb : L ≤ B) (i : Fin 3) (j : Fin 7) :
    Lifts (2*(B*t^Tall.labelExp)+4) (family G i j).2 := by
  have hu := Nat.mul_le_mul_right (t^Tall.labelExp) hb
  fin_cases j
  · exact rescale_lift G hp (G.bounded.lifted.mono hu) i
  · exact rescale_lift G hp ((G.bounded.oldOK i).1.mono hu) (left i)
  · exact rescale_lift G hp ((G.bounded.oldOK i).2.1.mono hu) (right i)
  · exact rescale_lift G hp ((G.bounded.newOK i).1.mono hu) (left i)
  · exact rescale_lift G hp ((G.bounded.newOK i).2.1.mono hu) (right i)
  · exact rescale_lift G hp (G.H i).C.hX (left i)
  · exact rescale_lift G hp (G.H i).C.hV (right i)

theorem common_lift (hp : 3 < p) (hb : L ≤ B) :
    ∃ (d : ℕ) (Z : ZMod p → Vec d), Lifts (22*(2*(B*t^Tall.labelExp)+4)) Z ∧
      ∀ i j, Extends (family G i j).2 Z := by
  obtain ⟨d,Z,hz,h⟩ := join_family (fun x : Fin 3 × Fin 7 => family G x.1 x.2)
    (fun x => family_lifts G hp hb x.1 x.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hz
  exact ⟨d,Z,hz,fun i j => h (i,j)⟩

#print axioms rescale_lift
#print axioms family_lifts
#print axioms common_lift

end Cyclic.Orders.Joint.Polarize
end
