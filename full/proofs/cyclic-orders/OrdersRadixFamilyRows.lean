import OrdersRadixMeasuredFamily

/-! One finite label and the distances on the measured pair family
suffice for simultaneous recovery. The label is attached to the
original triple, independently of the row or the comparison point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}


structure FamilyRows (U C L K : ℕ) (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (S : Point (ZMod p) → Prop) where
  family : PairFamily p U C n axis
  label : Point (ZMod p) → Fin (2^(K*n))
  compare : ∀ s t, S s → S t → label s = label t →
    family.Near (eps (L*n)) s t → RowsClose H axis s t

theorem SpatialRows.family [NeZero p] [Fact (Nat.Prime P)] {K : ℕ}
    {M : Measurements p P (fun i => (H i).width)}
    (h : SpatialRows H axis M a U B j z S) (hc : Fintype.card (Names a r n j) ≤ 2^(K*n)) :
    Nonempty (FamilyRows U (blockCost a r B) (spatialRate a r B) K H axis S) := by
  obtain ⟨R,hR,hc'⟩ := h
  obtain ⟨e⟩ : Nonempty (Names a r n j ↪ Fin (2^(K*n))) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  refine ⟨⟨measuredFamily R hR axis,fun s => e (M.names a n j axis z s),?_⟩⟩
  intro s t hs ht he hd
  exact hc' s t hs ht (e.injective he) ((measured_near R hR axis s t).mp hd)

#print axioms SpatialRows.family

end Cyclic.Orders.Joint.Radix
end
