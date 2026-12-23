import OrdersJointFive
import OrdersNearFourPairs

/-! Real Freiman data on a partial set of triples. The three term
orders index the missing coordinate of each pair. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

abbrev Point (H : Type) := H × H × H

variable {H V : Type} [AddCommGroup H] [AddCommGroup V]

structure Separate3 (D : Point H → Prop) (F : Point H → V) : Prop where
  first : ∀ b c, Freiman (fun a => D (a,b,c)) (fun a => F (a,b,c))
  second : ∀ a c, Freiman (fun b => D (a,b,c)) (fun b => F (a,b,c))
  third : ∀ a b, Freiman (fun c => D (a,b,c)) (fun c => F (a,b,c))

def Slice (D : Point H → Prop) (t u c d : Point H) :=
  ∀ a b w, a ∈ ({t.1,u.1,c.1,d.1} : Finset H) →
    b ∈ ({t.2.1,u.2.1,c.2.1,d.2.1} : Finset H) →
    w ∈ ({t.2.2,u.2.2,c.2.2,d.2.2} : Finset H) → D (a,b,w)

def Full (D : Point H → Prop) (c d : Point H) (t : Point H) :=
  Slice D t (c+d-t) c d

def shift (c d c' d' : Point H) := c'+d'-(c+d)

def Paired (D : Point H → Prop) (c d c' d' : Point H) (t : Point H) :=
  Full D c d t ∧ Full D c' d' (t+shift c d c' d')

def firstRow (F : Point H → V) (c d : Point H) (b w : H) :=
  F (c.1,b,w) + F (d.1,b,w)

def secondRow (F : Point H → V) (c d : Point H) (a w : H) :=
  F (c.1+d.1-a,c.2.1,w) + F (c.1+d.1-a,d.2.1,w)

def thirdRow (F : Point H → V) (c d : Point H) (a b : H) :=
  F (c.1+d.1-a,c.2.1+d.2.1-b,c.2.2) + F (c.1+d.1-a,c.2.1+d.2.1-b,d.2.2)

theorem expansion {D : Point H → Prop} {F : Point H → V} (h : Separate3 D F)
    {c d t : Point H} (hs : Full D c d t) :
    F t + F (c+d-t) = firstRow F c d t.2.1 t.2.2 - secondRow F c d t.1 t.2.2 +
      thirdRow F c d t.1 t.2.1 := by
  let u := c+d-t
  have eq : t+u = c+d := by unfold u; abel
  have e₁ := h.first t.2.1 t.2.2 t.1 u.1 c.1 d.1
    (hs _ _ _ (by simp) (by simp) (by simp)) (hs _ _ _ (by simp [u]) (by simp) (by simp))
    (hs _ _ _ (by simp) (by simp) (by simp)) (hs _ _ _ (by simp) (by simp) (by simp))
    (congrArg Prod.fst eq)
  have e₂ := h.second u.1 t.2.2 t.2.1 u.2.1 c.2.1 d.2.1
    (hs _ _ _ (by simp [u]) (by simp) (by simp)) (hs _ _ _ (by simp [u]) (by simp [u]) (by simp))
    (hs _ _ _ (by simp [u]) (by simp) (by simp)) (hs _ _ _ (by simp [u]) (by simp) (by simp))
    (congrArg (fun z => z.2.1) eq)
  have e₃ := h.third u.1 u.2.1 t.2.2 u.2.2 c.2.2 d.2.2
    (hs _ _ _ (by simp [u]) (by simp [u]) (by simp)) (hs _ _ _ (by simp [u]) (by simp [u]) (by simp [u]))
    (hs _ _ _ (by simp [u]) (by simp [u]) (by simp)) (hs _ _ _ (by simp [u]) (by simp [u]) (by simp))
    (congrArg (fun z => z.2.2) eq)
  change F t + F u = (F (c.1,t.2.1,t.2.2) + F (d.1,t.2.1,t.2.2)) -
    (F (u.1,c.2.1,t.2.2) + F (u.1,d.2.1,t.2.2)) +
    (F (u.1,u.2.1,c.2.2) + F (u.1,u.2.1,d.2.2))
  rw [← e₁,← e₂,← e₃]
  abel

#print axioms expansion
end Cyclic.Orders.Joint.Response
end
