import OrdersRecloseRestriction

/-! Every lower residue is separately Freiman
on the full projected graph. This property applies to the
real expression before reducing modulo one. -/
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


def Opposite.base (P : Opposite p r) (x y : ZMod p) : Vec r :=
  fun j => (P.Q j).eval (P.X x) (P.Y y)

lemma Opposite.Valid.residue {P : Opposite p r} (h : P.Valid n E i)
    {x y : ZMod p} (hxy : shadow E i x y) :
    Coord.integral (P.H (x,y) - P.base x y) :=
  fun j => h.integral hxy j

lemma Opposite.Ordinary.base {P : Opposite p r} (h : P.Ordinary E i) :
    Separate (fun u => shadow E i u.1 u.2) P.base := by
  constructor
  · intro a x y z w hx hy hz hw he
    have h₀ := h.2 _ _ _ _ (used_pair hx).2 (used_pair hy).2
      (used_pair hz).2 (used_pair hw).2 he
    funext j
    have h₁ := congrArg (P.Q j).right h₀
    have h₂ := congrArg ((P.Q j).bil (P.X a)) h₀
    simp only [map_add] at h₁ h₂
    simp only [Pi.add_apply,Opposite.base,NearFour.BiAffine.eval]
    linarith only [h₁,h₂]
  intro b x y z w hx hy hz hw he
  funext j
  exact NearFour.Exact.Axis.freiman_eval h.1 (P.Q j) (P.Y b) x y z w
    (used_pair hx).1 (used_pair hy).1 (used_pair hz).1 (used_pair hw).1 he

#print axioms Opposite.Valid.residue
#print axioms Opposite.Ordinary.base

end Cyclic.Orders.Joint.Response
end
