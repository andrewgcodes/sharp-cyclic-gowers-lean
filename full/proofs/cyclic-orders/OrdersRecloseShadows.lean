import OrdersRecloseSlice

/-! Run the three selections successively and keep
all the old and new pair tests valid on their entire pair
projections at once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open TripleSlope (companion entry)
open Refine (used)
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m r q a v : ℕ}
    {S : Sheet p} {D E : Point (ZMod p) → Prop}
open Refine (shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {i : Fin 3} {V : Type} [AddCommGroup V]


lemma CommonAt.enlarge {z : ZMod p} {T : Point (ZMod p) → Prop}
    (h : CommonAt D E i z) (ht : ∀ t, D t → T t) : CommonAt T E i z :=
  fun x y hx => ht _ (h x y hx)

theorem common_slices [NeZero p] (hp : eps n ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (8*n+7) ≤ pr E ∧
      ∀ i, ∃ a, CommonAt D E i a := by
  obtain ⟨E₀,h₀,e₀,a₀,ha⟩ := one_slice 0 hp
  obtain ⟨E₁,h₁,e₁,a₁,hb⟩ := one_slice 1 e₀
  obtain ⟨E₂,h₂,e₂,a₂,hc⟩ := one_slice 2 e₁
  rw [show ((n*2+1)*2+1)*2+1=8*n+7 by omega] at e₂
  refine ⟨E₂,fun x hx => h₀ _ (h₁ _ (h₂ x hx)),e₂,?_⟩
  intro i
  fin_cases i
  · exact ⟨a₀,(ha.restrict h₁).restrict h₂⟩
  · exact ⟨a₁,(hb.enlarge h₀).restrict h₂⟩
  exact ⟨a₂,(hc.enlarge h₁).enlarge h₀⟩

theorem freiman_shadows [NeZero p] (hp : eps n ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (8*n+7) ≤ pr E ∧
      ∀ i, ∀ {V : Type} [AddCommGroup V] (f : ZMod p → ZMod p → V),
      (∀ a, Separate (fun u => D (point i u.1 u.2 a)) f) →
      Separate (fun u => shadow E i u.1 u.2) f := by
  obtain ⟨E,hE,he,h⟩ := common_slices hp
  refine ⟨E,hE,he,?_⟩
  intro i V _ f hf
  obtain ⟨a,ha⟩ := h i
  exact ha.separate (hf a)

#print axioms common_slices
#print axioms freiman_shadows

end Cyclic.Orders.Joint.Response
end
