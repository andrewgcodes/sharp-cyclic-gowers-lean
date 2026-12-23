import OrdersActivationSymbol

/-! An actual word on the final domain has all written
incidences at both references. The two additional hypotheses
are its recurrence and the extra ordinary equation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

def entries {A : Fin 3 → Type} (u : A 0) (v : A 1) (w : A 2) : ∀ i, A i :=
  Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i)))

def Domain := allCorners Y.E Y.a Y.c

def Often (o : Fin 6) (a : ZMod p) (v : Written p) :=
  eval (Y.pair.Z o ∘ v.1) v.2 = 0 ∧
  eps k ≤ pr (Star (Y.E ∘ (Y.clocks.tasks o).order) a v)

lemma at_refs (o : Fin 6) (a b : ZMod p) (v : Written p)
    (h : Star (Y.Domain ∘ (Y.clocks.tasks o).order) a v b) :
    Star (Z.chosen.D ∘ (Y.clocks.tasks o).order) a v (Board.label (missing o) Y.c) ∧
    Star (Z.chosen.D ∘ (Y.clocks.tasks o).order) a v (Board.label (missing o) Y.a) := by
  constructor
  · intro i
    have he := h i
    apply Y.sub
    fin_cases o
    · exact incidences he (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
    · exact incidences he (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
    · exact incidences he (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · intro i
    have he := h i
    apply Y.sub
    fin_cases o
    · exact incidences he (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
    · exact incidences he (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
    · exact incidences he (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl)
    · exact incidences he (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)

def mark (o : Fin 6) (a b : ZMod p) (v : Written p)
    (hv : (Y.clocks.tasks o).valid v) (h0 : ∑ i, v.2 i = 0)
    (h : Star (Y.Domain ∘ (Y.clocks.tasks o).order) a v b)
    (hm : Y.Often o a v) : Y.LetterAt (missing o) :=
  ⟨o,rfl,a,v,hv,h0,hm.1,hm.2,(Y.at_refs o a b v h).1,(Y.at_refs o a b v h).2⟩

theorem marked (o : Fin 6) (a b : ZMod p) (v : Written p)
    (hv : (Y.clocks.tasks o).valid v) (h0 : ∑ i, v.2 i = 0)
    (h : Star (Y.Domain ∘ (Y.clocks.tasks o).order) a v b)
    (hm : Y.Often o a v) :
    Y.atPoint (missing o) (some (Y.mark o a b v hv h0 h hm)) b := by
  intro e he
  have h₁ := Option.some.inj he
  subst e
  intro i
  exact Y.sub _ (h i).1.1.1

#print axioms marked
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
