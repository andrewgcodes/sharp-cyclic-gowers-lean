import OrdersPolarEdges

/-! Relate the visible Freiman hypotheses on each
projection to the coordinate supports of the common mask. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (Freiman Lifts)
variable {V : Type} [AddCommGroup V]
    {a : X p r} {b : Fin (copiesDiag r) → ZMod p} {c : ZMod p}
    {h : X p r} {D : X p r → Prop} {i : Fin r} {Z : ZMod p → V}


open Response (Point toSteps Sheet present_pair)
open Response.TripleSlope (companion)
open Response.Refine (left right shadow used)

variable {E : Point (ZMod p) → Prop}

lemma node_pair (i : Fin 3) (z : X p 3) :
    companion i ((toSteps p).symm z) = (z (left i),z (right i)) := by
  fin_cases i <;> rfl

lemma support_used (i : Fin 3) {x : ZMod p}
    (hx : usedAt (E ∘ (toSteps p).symm) i x) : used E i x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨(toSteps p).symm z,hz,by fin_cases i <;> rfl⟩

lemma support_pair (i : Fin 3) {z : X p 3} (hz : E ((toSteps p).symm z)) :
    shadow E i (z (left i)) (z (right i)) := by
  have he := present_pair hz i
  rwa [node_pair] at he

lemma from_left {i : Fin 3} (hz : Freiman (fun x => ∃ y, shadow E i x y) Z) :
    Freiman (usedAt (E ∘ (toSteps p).symm) (left i)) Z := by
  have hu (x) (hx : usedAt (E ∘ (toSteps p).symm) (left i) x) : ∃ y, shadow E i x y := by
    obtain ⟨z,he,rfl⟩ := hx
    exact ⟨_,support_pair i (z:=z) he⟩
  exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hz _ _ _ _ (hu _ h₁) (hu _ h₂) (hu _ h₃) (hu _ h₄)

lemma from_right {i : Fin 3} (hz : Freiman (fun y => ∃ x, shadow E i x y) Z) :
    Freiman (usedAt (E ∘ (toSteps p).symm) (right i)) Z := by
  have hu (y) (hy : usedAt (E ∘ (toSteps p).symm) (right i) y) : ∃ x, shadow E i x y := by
    obtain ⟨z,he,rfl⟩ := hy
    exact ⟨_,support_pair i (z:=z) he⟩
  exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hz _ _ _ _ (hu _ h₁) (hu _ h₂) (hu _ h₃) (hu _ h₄)

lemma from_sheet {S : Sheet p} (hs : S.Ordinary E) (i : Fin 3) (j : Sheet.Slot) :
    Freiman (usedAt (E ∘ (toSteps p).symm) i) (S.axes j).2 :=
  fun _ _ _ _ h₁ h₂ h₃ h₄ => hs i j _ _ _ _ (support_used i h₁)
    (support_used i h₂) (support_used i h₃) (support_used i h₄)

#print axioms node_pair
#print axioms support_pair
#print axioms from_left
#print axioms from_right
#print axioms from_sheet

end Cyclic.Orders.Joint.Polarize
end
