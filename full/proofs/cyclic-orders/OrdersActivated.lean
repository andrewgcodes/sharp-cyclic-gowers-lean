import OrdersCommonFifth

/-! An activated letter is an actual written word with the
specified recurrence and support at both reference labels. -/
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

open Cyclic.Orders.Joint.Drift (Space real step)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Pilot (Star Measure)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} {X : Q.Clocks W k}
  {A J K t b : ℕ} {E : Point (ZMod p) → Prop}

theorem eligible (X : Q.Clocks W k) (o : Fin 6) (a c : ZMod p) (j : Written p)
    (hj : (X.tasks o).valid j) (hs : Star (Q.D ∘ (X.tasks o).order) a j c) :
    B.eligible (missing o) c (Measure (X.tasks o).q a j) := by
  fin_cases o
  · exact Or.inl ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩
  · exact Or.inl ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩
  · exact Or.inl ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩
  · exact Or.inr ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩
  · exact Or.inr ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩
  exact Or.inr ⟨a,j.1,j.2,hj,fun t => Q.sub _ (hs t),rfl⟩

theorem evaluates (X : Q.Clocks W k) (o : Fin 6) (c : ZMod p) (e : Fin B.count → ℝ) :
    (X.tasks o).C c e = Q.C (missing o) c e := by
  fin_cases o <;> rfl

structure Active (Y : X.Both A J K t b E) (i : Fin 3) (c c' : ZMod p) where
  order : Fin 6
  slot : missing order = i
  a : ZMod p
  j : Written p
  valid : (X.tasks order).valid j
  mass : (∑ z, j.2 z) = 0
  zero : eval (Y.Z order ∘ j.1) j.2 = 0
  recurrent : eps k ≤ pr (Star (E ∘ (X.tasks order).order) a j)
  first : Star (Q.D ∘ (X.tasks order).order) a j c
  second : Star (Q.D ∘ (X.tasks order).order) a j c'

namespace Active
variable {Y : X.Both A J K t b E} {i : Fin 3} {c c' : ZMod p}
    (e : Active Y i c c')

def value := Measure (X.tasks e.order).q e.a e.j

def clock := ((X.tasks e.order).clocks e.a).P e.j

theorem mem : e.clock ∈ Y.S i := by
  have H := Y.lands _ _ _ e.valid e.mass e.zero e.recurrent
  rw [e.slot] at H
  exact H

theorem first_label : B.eligible i c e.value := by
  have h := eligible X e.order e.a _ e.j e.valid e.first
  rw [e.slot] at h
  exact h

theorem second_label : B.eligible i c' e.value := by
  have h := eligible X e.order e.a _ e.j e.valid e.second
  rw [e.slot] at h
  exact h

theorem test (hE : ∀ z, E z → Q.D z) :
    Close (step Q.U W) (2^(B.length+(l+1)+1+1))
      (real Q.U W (Q.C i c e.value-Q.C i c' e.value)-e.clock (c-c')) := by
  have hs : eps k ≤ pr (Star (Q.D ∘ (X.tasks e.order).order) e.a e.j) :=
    e.recurrent.trans (Cube.pr_mono fun _ h j => hE _ (h j))
  have h := ((X.tasks e.order).clocks e.a).fit e.j e.valid hs c c' e.first e.second
  rw [evaluates,evaluates,e.slot] at h
  exact h

#print axioms test
end Active
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
