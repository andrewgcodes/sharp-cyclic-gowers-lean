import OrdersFixedWordsAdjust

/-! Equal colours and totals cancel both prototype
terms, leaving only two errors from each triple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tests
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr pr_mono)
open Ordered (Idx)
open NearFour (Vec)
open NearFour.Three (Pass Family box_add box_sub box_neg)
open Drop (Trio total move)
open Replicas (three)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [AddCommGroup I] [Fintype I]
    {l n k d r e A m j s C b : ℕ} {W : Vec d} {U : Vec r}

section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def pay (x : Trio I) (u v w : Value I n) :=
  row u x.1 + row v x.2.1 + row w x.2.2

def accepted (x : Trio I) (h : Ask I → Prop) :=
  h (edge x.1 x.2.1) ∧ h (edge (x.1+x.2.1) x.2.2)

def main (v : Value I n) (c : Colour n) (t : I) := row v t + proto v c.1 + proto v c.2

omit [Fintype I] in
lemma expand {x : Trio I} {c : Colour n} {v : Value I n}
    (hc : colour key x = c) (hx : accepted x (TrueAt key P W l v)) :
    IBox (l+1) W (pay x v v v - main v c (total x)) := by
  subst c
  have h₁ : IBox l W (delta key v x.1 x.2.1) := hx.1
  have h₂ : IBox l W (delta key v (x.1+x.2.1) x.2.2) := hx.2
  unfold delta at h₁ h₂
  dsimp only [pay,main,colour,total]
  convert box_add h₁ h₂ using 1
  abel

omit [Fintype I] in
lemma subtract {x y : Trio I} {c : Colour n} {v : Value I n}
    (hx : colour key x = c) (hy : colour key y = c) (ht : total x = total y)
    (hv : accepted x (TrueAt key P W l v)) (hw : accepted y (TrueAt key P W l v)) :
    IBox (l+2) W (pay x v v v - pay y v v v) := by
  have h := (expand hx hv).sub (expand hy hw)
  rwa [ht,sub_sub_sub_cancel_right] at h

#print axioms expand
#print axioms subtract
end

/-! The reference payment is the same for all roles.
Requirements involving a live label remain unary in that label. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def shared (z : Trio I) (s : I × I) (h : Ask I → Prop) :=
  reference D z.1 s.1 h ∧ reference D z.2.1 s.2 h ∧ reference D z.2.2 (-(s.1+s.2)) h ∧
  accepted z h ∧ accepted (move z s) h

def request (z : Trio I) (w : Fin j → I × I) (a : I) (f : I × I → I) (h : Ask I → Prop) :=
  ∀ i, h (edge a (f (w i))) ∧ h (single (a+f (w i))) ∧ shared D z (w i) h

lemma self (v : Value I n) : Match D (l+1) (v-v) := by
  intro i
  rw [sub_self]
  exact ⟨IBox.zero _ _,IBox.zero _ _⟩

variable {D} (T : Second D A C)

set_option maxHeartbeats 2800000 in
theorem correction {x : Trio I} (hx : T.E x) {u v w : Value I n}
    (hk : l+4 ≤ k) (hm : m ≤ l)
    (hu : request D T.z T.w x.1 Prod.fst (TrueAt key P W l u))
    (hv : request D T.z T.w x.2.1 Prod.snd (TrueAt key P W l v))
    (hw : request D T.z T.w x.2.2 (fun h => -(h.1+h.2)) (TrueAt key P W l w))
    (ev : Match D (l+1) (v-u)) (ew : Match D (l+1) (w-u)) (i : Fin j) :
    IBox (l+4) (Fin.append W D.U) (pay x u v w - pay (move x (T.w i)) u v w) := by
  obtain ⟨ha,hb,hc⟩ := T.ref.1
  obtain ⟨hd,he,hf⟩ := (T.other_ref i).1
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (T.same x hx i)
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  have h := (hu i).2.2
  have hi := adjust D hk hm ha hd h₁ h.1 h.1 (self D u) (hu i).1
  have hj := adjust D hk hm hb he h₂ (hv i).2.2.2.1 h.2.1 ev (hv i).1
  have hk' := adjust D hk hm hc hf h₃ (hw i).2.2.2.2.1 h.2.2.1 ew (hw i).1
  have hg := box_add (box_add hi hj) (hk'.mono (Nat.le_succ _))
  have hq := subtract T.ref.2 (T.other_ref i).2 (Drop.move_total T.z (T.w i)).symm
    h.2.2.2.1 h.2.2.2.2
  have hr := hq.append (IBox.zero D.U _)
  rw [add_zero] at hr
  have hh := box_add hg (hr.mono (Nat.le_succ _))
  simp only [change,pay,move] at hh ⊢
  convert hh using 1
  abel

#print axioms correction
end

/-! Evaluate three observations on one selected
triple. The list in the conclusion is attached to the total and
does not depend on which observations have been supplied. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

variable {D} (T : Second D A C)

theorem payment {x : Trio I} (hx : T.E x) {u v w : Value I n}
    (hk : l+4 ≤ k) (hm : m ≤ l) (ha : l+5 ≤ A)
    (hu : request D T.z T.w x.1 Prod.fst (TrueAt key P W l u))
    (hv : request D T.z T.w x.2.1 Prod.snd (TrueAt key P W l v))
    (hw : request D T.z T.w x.2.2 (fun h => -(h.1+h.2)) (TrueAt key P W l w))
    (ev : Match D (l+1) (v-u)) (ew : Match D (l+1) (w-u)) :
    IBox m (T.U (total x)) (pay x u v w) := by
  apply T.test x hx
  intro i
  have h₁ : Wide.Pair (P (x.1+(T.w i).1)) W l l (row u (x.1+(T.w i).1)) := (hu i).2.1
  have h₂ : Wide.Pair (P (x.2.1+(T.w i).2)) W l l (row v (x.2.1+(T.w i).2)) := (hv i).2.1
  have h₃ : Wide.Pair (P (x.2.2+ -((T.w i).1+(T.w i).2))) W l l
    (row w (x.2.2+ -((T.w i).1+(T.w i).2))) := (hw i).2.1
  obtain ⟨a,b,h₄,h₅,he⟩ := h₃
  have ht : Wide.Pair (three P (move x (T.w i))) W l (l+2) (pay (move x (T.w i)) u v w) :=
    Replicas.plus (Replicas.plus h₁ h₂) ⟨a,b,h₄,h₅.mono (Nat.le_succ _),he⟩
  exact Replicas.cover ht (correction T hx hk hm hu hv hw ev ew i) (by omega) (by omega) ha

#print axioms payment
end

end Cyclic.Orders.Joint.Tests
end
