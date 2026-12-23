import OrdersChartObservations

/-! Read a difference of two opposite slopes by a marked
progression step. The multiplier is the actual gap in that
progression. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)

lemma read_pack (ref : Coeff r → ZMod p) (g : Coeff r →+ G) (s : ZMod p) :
    A.read ref s (A.pack g) = g (diff A.coarse ref A.fine s) := by
  rw [read,Joint.Scale.evaluate_sub,A.pack_apply,A.pack_apply,diff,map_sub]

theorem increment (h : represents π m A.fine A.coarse P f F Y U V)
    (hr : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    {s : ZMod p} {w : Coeff r} (q : Edge p B) (hq : q.live (Both P A.coarse ref s))
    (he : q.reads Z (A.vec w)) :
    Close π (2^(m+3)) (A.read ref s (A.pack (Y q.head - Y q.tail)) -
      q.den • slant A.coarse ref F s (A.trim w)) := by
  have hz : Z q.head-Z q.tail = A.vec (q.den • w) := by
    rw [map_nsmul]
    exact he
  obtain ⟨hc,hf⟩ := A.secant hz
  have hh := Plane.rectangle h hr hq.1 hq.2 hc
  rw [hf,map_nsmul,map_nsmul] at hh
  rw [A.read_pack]
  exact hh

theorem candidate (h : represents π m A.fine A.coarse P f F Y U V)
    (hr : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    {s : ZMod p} {w : Coeff r} (q : Edge p B) (hq : q.live (Both P A.coarse ref s))
    (he : q.reads Z (A.vec w)) (g : Fin r → G) (hg : q.den • g = A.pack (Y q.head - Y q.tail)) :
    Admissible π (B+1) (2^(m+3)) (A.read ref s (A.trimVec g) -
      (slant A.coarse ref F s).comp A.trim w) := by
  refine ⟨q.den,q.pos,q.bound,?_⟩
  rw [smul_sub,A.read_trim,← map_nsmul,hg,AddMonoidHom.comp_apply]
  exact A.increment h hr q hq he

#print axioms candidate
end Data
end Cyclic.Orders.Joint.Chart
end
