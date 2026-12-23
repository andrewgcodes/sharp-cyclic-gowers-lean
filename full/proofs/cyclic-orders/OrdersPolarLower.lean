import OrdersPolarPure

/-! Both the unrepaired old residues and the
biaffine part of each expanded new pair are ordinary
products on the same visible list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
variable (hz : extendsAll G Z)


lemma coarse_affine (j : Fin (1+G.S.d+G.S.d)) :
    ∃ (c : ℝ) (M : Vec G.S.d →ₗ[ℝ] ℝ),
      ∀ x, G.S.coarseSlot x j = c + M (G.S.X x) := by
  cases j using Fin.addCases with
  | left j =>
    cases j using Fin.addCases with
    | left k => exact ⟨1,0,by intro x;simp [Sheet.coarseSlot,Response.collect]⟩
    | right k => exact ⟨0,0,by intro x;simp [Sheet.coarseSlot,Response.collect]⟩
  | right j =>
    refine ⟨0,(LinearMap.proj j).comp G.S.C,fun x => ?_⟩
    simp [Sheet.coarseSlot,Response.collect]

include hz in
lemma old_plain (i : Fin 3) (j : Fin (1+G.S.d+G.S.d)) (a : Fin (G.S.oldWidth i)) :
    (fun x => G.S.coarseSlot (entry i x) j *
      (G.S.old i).base (companion i x).1 (companion i x).2 a) ∈ plain G Z := by
  obtain ⟨c,M,hM⟩ := coarse_affine G j
  have hu : Freiman (usedAt (G.D ∘ (toSteps p).symm) (left i)) (G.S.old i).X :=
    from_sheet G.ordinary (left i) (some (i,false,false))
  have hv : Freiman (usedAt (G.D ∘ (toSteps p).symm) (right i)) (G.S.old i).Y :=
    from_sheet G.ordinary (right i) (some (i,false,true))
  simp only [hM]
  exact plain_product G Z i c M ((G.S.old i).Q a) hu hv hz (hz i 1) (hz i 2)

include hz in
lemma new_plain (i : Fin 3) (j : Fin G.S.d) (a : Fin (G.S.newWidth i)) :
    (fun x => G.S.X (entry i x) j *
      ((G.H i).Q a).eval ((G.H i).C.X (companion i x).1)
        ((G.H i).C.V (companion i x).2)) ∈ plain G Z := by
  have hu := from_left (E:=G.D) (i:=i) (G.H i).C.frX
  have hv := from_right (E:=G.D) (i:=i) (G.H i).C.frV
  simpa only [LinearMap.proj_apply,zero_add] using
    plain_product G Z i 0 (LinearMap.proj j) ((G.H i).Q a) hu hv hz (hz i 5) (hz i 6)

#print axioms coarse_affine
#print axioms old_plain
#print axioms new_plain

end Cyclic.Orders.Joint.Polarize
end
