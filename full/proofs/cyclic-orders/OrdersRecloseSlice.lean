import OrdersRecloseResidue

/-! Find one fixed completion of every retained
projected pair. This uses the mean square of the completion
density and makes no assumption about intersections of four
arbitrary fibers. -/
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


def CommonAt (D E : Point (ZMod p) → Prop) (i : Fin 3) (a : ZMod p) :=
  ∀ x y, shadow E i x y → D (point i x y a)

lemma one_slice [NeZero p] (i : Fin 3) (hp : eps n ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (n*2+1) ≤ pr E ∧ ∃ a, CommonAt D E i a := by
  let e := (Equiv.prodComm (ZMod p × ZMod p) (ZMod p)).trans (TripleSlope.turn i)
  obtain ⟨a,_,ha⟩ := Probe.one D e hp (fun _ => True) (by
    simp [pr,Law.probability];exact (eps_pos _).le)
  refine ⟨_,fun _ h => h.1,ha,a,?_⟩
  rintro x y ⟨z,hz⟩
  have hh : (e.symm (point i x y z)).1 = (x,y) := (TripleSlope.on_line i (x,y) z).1
  have he := hz.2
  rw [hh] at he
  exact he

lemma CommonAt.restrict {z : ZMod p} {T : Point (ZMod p) → Prop}
    (h : CommonAt D E i z) (ht : ∀ t, T t → E t) : CommonAt D T i z := by
  rintro x y ⟨t,ht'⟩
  exact h x y ⟨t,ht _ ht'⟩

lemma CommonAt.separate {z : ZMod p} {f : ZMod p → ZMod p → V}
    (h : CommonAt D E i z)
    (hs : Separate (fun u => D (point i u.1 u.2 z)) f) :
    Separate (fun u => shadow E i u.1 u.2) f := by
  constructor
  · exact fun a w x y t hw hx hy ht => hs.1 a w x y t
      (h _ _ hw) (h _ _ hx) (h _ _ hy) (h _ _ ht)
  exact fun a w x y t hw hx hy ht => hs.2 a w x y t
    (h _ _ hw) (h _ _ hx) (h _ _ hy) (h _ _ ht)

#print axioms one_slice
#print axioms CommonAt.restrict
#print axioms CommonAt.separate

end Cyclic.Orders.Joint.Response
end
