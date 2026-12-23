import OrdersRecloseCut

/-! Impose the restriction on the shared list and
both lists in each of the six opposite-pair descriptions. -/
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
variable {p n m r q a v : ℕ} [NeZero p]
    {S : Sheet p} {D E : Point (ZMod p) → Prop}


abbrev Sheet.Slot := Option (Fin 3 × Bool × Bool)

def Sheet.axes (S : Sheet p) : Sheet.Slot → Σ d, ZMod p → Vec d
  | none => ⟨S.d,S.X⟩
  | some (i,false,false) => ⟨_,(S.old i).X⟩
  | some (i,false,true) => ⟨_,(S.old i).Y⟩
  | some (i,true,false) => ⟨_,(S.slope i).lower.X⟩
  | some (i,true,true) => ⟨_,(S.slope i).lower.Y⟩

def Sheet.Ordinary (S : Sheet p) (E : Point (ZMod p) → Prop) :=
  ∀ j i, Freiman (used E j) (S.axes i).2

omit [NeZero p] in
lemma Sheet.Ordinary.restrict (h : S.Ordinary D) (hE : ∀ t, E t → D t) :
    S.Ordinary E := by
  intro j i
  have he : ∀ x, used E j x → used D j x := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hE z hz,rfl⟩
  exact fun w x y z hw hx hy hz =>
    h j i w x y z (he _ hw) (he _ hx) (he _ hy) (he _ hz)

theorem Sheet.Bounded.cut (h : S.Bounded D n r q a) (hd : eps v ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (v+(2*n+4)*39) ≤ pr E ∧ S.Ordinary E := by
  have hh (i : Sheet.Slot) : Lifts n (S.axes i).2 := by
    rcases i with _|⟨i,_|_,_|_⟩
    · exact h.lifted
    · exact (h.oldOK i).1
    · exact (h.oldOK i).2.1
    · exact (h.newOK i).1
    · exact (h.newOK i).2.1
  have hN : 3*Fintype.card Sheet.Slot = 39 := by simp [Sheet.Slot]
  rw [← hN]
  exact cut_family S.axes hh hd

#print axioms Sheet.Ordinary.restrict
#print axioms Sheet.Bounded.cut

end Cyclic.Orders.Joint.Response
end
