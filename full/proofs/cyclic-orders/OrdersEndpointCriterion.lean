import OrdersEndpointPublic

/-! A direct criterion at every arity. In the fifth order
specialization there is only one new arity, and the
previous inverse is already available. -/
noncomputable section
namespace Cyclic.Orders.Joint.Endpoint
open Finset Gowers
open NearFour (blockIndex)
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p k d n D A B C : ℕ}
open Arity
variable {b : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


def Scores (d b : ℕ) : Prop :=
  ∃ A B n₀ : ℕ, ∀ t : ℕ, 2 ≤ t → n₀ ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      Glue.unit f → eps (t^b) ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) →
        Public d A B (t^b) f

theorem Scores.scaled (h : Scores d b) : Scaled d b := by
  obtain ⟨A,B,n₀,H⟩ := h
  refine ⟨A+B+1,n₀,by omega,fun t ht ht₀ => ?_⟩
  obtain ⟨P,hP⟩ := H t ht ht₀
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  exact (hP hp hf hu).readout hf (Nat.one_le_pow b t (by omega))

theorem of_scores (s : ℕ) (hs : 2 ≤ s)
    (h : ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → ∃ b, 3 ≤ b ∧ Scores j b) :
    Simultaneous s := by
  apply (simultaneous_iff s).mpr
  refine Through.combined ?_ hs
  intro j hj hjs prev
  obtain ⟨b,hb,hu⟩ := h j hj hjs prev
  exact hu.scaled.signal hb

theorem fifth (hb : 3 ≤ b) (h : Scores 2 b) : Simultaneous 5 := by
  refine of_scores 5 (by decide) ?_
  intro j hj hjs _
  have he : j = 2 := by omega
  subst j
  exact ⟨b,hb,h⟩

#print axioms Scores.scaled
#print axioms of_scores
#print axioms fifth

end Cyclic.Orders.Joint.Endpoint
end
