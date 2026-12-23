import SharpPartnersMeasureHaar
import SharpPartnersMeasureMap
import Mathlib.MeasureTheory.Integral.MeanInequalities

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

abbrev Param (G : Type) := G × G × G × G × G
abbrev Vertex := Bool × Bool × Bool × Bool

variable {G : Type}

def law [MeasurableSpace G] (m : Measure G) : Measure (Param G) :=
  m.prod (m.prod (m.prod (m.prod m)))

def density {X : Type} [MeasurableSpace X] (m : Measure X) (p : X → ℝ) :=
  m.withDensity (fun x => ENNReal.ofReal (p x))

def product (p : G → ℝ) (z : Param G) :=
  p z.1 * (p z.2.1 * (p z.2.2.1 * (p z.2.2.2.1 * p z.2.2.2.2)))

def first3 (z : Param G) : Three G := (z.1,z.2.1,z.2.2.1)

variable [AddCommGroup G]

def point (j : Vertex) (z : Param G) : G :=
  z.1 + (if j.1 then z.2.1 else 0) + (if j.2.1 then z.2.2.1 else 0) +
    (if j.2.2.1 then z.2.2.2.1 else 0) + (if j.2.2.2 then z.2.2.2.2 else 0)

def coords (j : Vertex) (z : Param G) : Param G :=
  let x := point j z
  (x, x + (if j.1 then -z.2.1 else z.2.1),
    x + (if j.2.1 then -z.2.2.1 else z.2.2.1),
    x + (if j.2.2.1 then -z.2.2.2.1 else z.2.2.2.1),
    x + (if j.2.2.2 then -z.2.2.2.2 else z.2.2.2.2))

def face (z : Param G) : Four G :=
  (z.1,z.1+z.2.1,z.1+z.2.2.1,z.1+z.2.1+z.2.2.1)

def w (p : G → ℝ) (j : Vertex) (z : Param G) := product p (coords j z)

def bound (p : G → ℝ) (z : Param G) := (∏ j : Vertex, w p j z) ^ (1/16:ℝ)

lemma card_vertex : Fintype.card Vertex = 16 := by decide

abbrev root : Vertex := (false,false,false,false)
abbrev east : Vertex := (true,false,false,false)
abbrev north : Vertex := (false,true,false,false)
abbrev diagonal : Vertex := (true,true,false,false)
abbrev up : Vertex := (false,false,true,false)
abbrev last : Vertex := (false,false,false,true)

def incident : Finset Vertex := {root,east,north,up,last}

lemma card_incident : incident.card = 5 := by decide

end Cyclic.Sharp.Star
end
