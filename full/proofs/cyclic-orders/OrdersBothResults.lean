import OrdersBothEvaluate

/-! Convert the chosen plane estimates into defects on
the two axes of the same projected domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point Panel)
open TripleSlope (companion entry)
open NearFour.Metric (Close)
open Joint.Scale (projected bundle)
open NearFour.ShortGrid (Coeff)
variable {i j l : Fin 3} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {g : ZMod p → ZMod p → G} {m : ℕ}

variable {a K C : ℕ} {Z : ZMod p → Vec d} (A : Joint.Chart.Data n K C Z)
  {B : ZMod p × ZMod p → Coeff d →+ G}
  {d₀ : ℕ} {π₀ : Vec d₀ →+ G}

variable {w : ℕ}

def Result (A : Frame p i j l) (π : E →+ G) (m : ℕ) (D : Point (ZMod p) → Prop)
    (g : ZMod p → ZMod p → G) :=
  ∀ z q, Quad (Joint.Scale.projected (A.slice D z)) q →
    Close π (2^m) (alt4 (fun t => Function.uncurry g (companion i (A.path z 0 t))) q)

omit [NeZero p] in
theorem Result.front {g : ZMod p → ZMod p → G}
    (h : Result (front p i) π m D g) : Defect π m D i g := by
  intro z q hq
  have he := h z q hq
  have hh (t : ZMod p) : companion i ((Refine.front p i).path z 0 t) = (t,z) := (order i 0 t z).1
  simpa only [hh,Function.uncurry] using he

omit [NeZero p] in
theorem Result.back {g : ZMod p → ZMod p → G}
    (h : Result (back p i) π m D g) : Mirror π m D i g := by
  intro z q hq
  have he := h z q hq
  have hh (t : ZMod p) : companion i ((Refine.back p i).path z 0 t) = (z,t) := (order i 0 t z).2
  simpa only [hh,Function.uncurry] using he

#print axioms Result.front
#print axioms Result.back
end Refine
end Cyclic.Orders.Joint.Response
end
