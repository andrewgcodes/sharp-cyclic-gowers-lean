import OrdersPolarTriaffine

/-! Concatenate a finite family of ordinary lists.
The common tuple keeps every original list as a linear
image, with total bit cost linear in the family size. -/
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


abbrev ListData (p : ℕ) := Σ d, ZMod p → Vec d

variable {I : Type} [Fintype I] [Nonempty I]

theorem join_family (F : I → ListData p) (hf : ∀ i, Lifts n (F i).2) :
    ∃ (d : ℕ) (X : ZMod p → Vec d), Lifts ((Fintype.card I+1)*n) X ∧
      ∀ i, Extends (F i).2 X := by
  have hs (S : Finset I) :
      ∃ (d : ℕ) (X : ZMod p → Vec d), Lifts ((S.card+1)*n) X ∧
        ∀ i ∈ S, Extends (F i).2 X := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      refine ⟨(F i).1,(F i).2,?_,by simp⟩
      simpa using hf i
    | @insert i S hi ih =>
      obtain ⟨d,X,hX,h⟩ := ih
      let Y := fun x => Fin.append (X x) ((F i).2 x)
      refine ⟨d+(F i).1,Y,?_,?_⟩
      · rw [card_insert_of_notMem hi,add_mul (S.card+1),one_mul]
        exact join_lifts hX (hf i)
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨back _ _,fun x => back_append _ _⟩
      exact (h k hk).trans ⟨front _ _,fun x => front_append _ _⟩
  obtain ⟨d,X,hX,h⟩ := hs univ
  exact ⟨d,X,hX,fun i => h i (mem_univ i)⟩

#print axioms join_family

end Cyclic.Orders.Joint.Polarize
end
