import OrdersRecloseOrdinary

/-! Freiman control of the ordinary lists persists
on the actual pair projections after any further thinning. -/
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
variable {i : Fin 3}


lemma Sheet.Bounded.restrict [NeZero p] (h : S.Bounded D n r q a)
    (hs : ∀ t, E t → D t) : S.Bounded E n r q a :=
  ⟨h.lifted,h.clock,h.coarse_linear,h.coarse_size,h.pos,h.price,
    fun i => (h.oldOK i).mono le_rfl hs,h.oldRank,
    fun i => (h.newOK i).mono le_rfl hs,h.newRank,h.topRank,h.wordRank,h.side,h.alphabet⟩

lemma Sheet.Exact.restrict {F : Point (ZMod p) → ℝ} (h : S.Exact D F n)
    (hs : ∀ t, E t → D t) : S.Exact E F n :=
  fun t ht => h t (hs t ht)

lemma used_pair {x y : ZMod p} (h : shadow E i x y) :
    used E (left i) x ∧ used E (right i) y := by
  obtain ⟨z,hz⟩ := h
  exact ⟨⟨_,hz,by fin_cases i <;> rfl⟩,⟨_,hz,by fin_cases i <;> rfl⟩⟩

def Opposite.Ordinary (P : Opposite p r) (E : Point (ZMod p) → Prop) (i : Fin 3) :=
  Freiman (used E (left i)) P.X ∧ Freiman (used E (right i)) P.Y

lemma Sheet.Ordinary.old_pair (h : S.Ordinary E) (i : Fin 3) :
    (S.old i).Ordinary E i :=
  ⟨h _ (some (i,false,false)),h _ (some (i,false,true))⟩

lemma Sheet.Ordinary.new_pair (h : S.Ordinary E) (i : Fin 3) :
    (S.slope i).lower.Ordinary E i :=
  ⟨h _ (some (i,true,false)),h _ (some (i,true,true))⟩

#print axioms Sheet.Bounded.restrict
#print axioms used_pair
#print axioms Sheet.Ordinary.old_pair
#print axioms Sheet.Ordinary.new_pair

end Cyclic.Orders.Joint.Response
end
