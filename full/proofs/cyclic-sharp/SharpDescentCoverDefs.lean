import SharpCoordMode
import SharpDescentMaskMode
import SharpPartnersReflectSplit
import SharpPartnersReflectNorm

/-! Real-cover notation. The phase in the canonical section is explicit
and independent of the function being tested. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord
open Cyclic.Sharp.Star (Param)
open scoped Matrix ComplexConjugate
set_option autoImplicit false

variable {d : ℕ} (G : Model d)

abbrev Cover := Horiz G × Z (count G 2)
abbrev Extension (χ : Z (count G 3)) := Ext (M G χ)

def rawMode (f : G.Space → ℂ) (χ : Z (count G 3)) (u : Cover G) :=
  mode G f u.1 u.2 χ

def cellMode (f : G.Space → ℂ) (χ : Z (count G 3)) (x : Extension G χ) :=
  rawMode G f χ (Ext.sectionRep x)

def shiftVector (χ : Z (count G 3)) (n : Z (count G 1)) : Cover G :=
  (realZ n,M G χ *ᵥ n)

def adjustment (χ : Z (count G 3)) (u : Cover G) :=
  Gowers.e (modePhase G χ (Ext.floorTuple u.1) (Ext.sectionRep (Ext.lift (M G χ) u)))

def coverPhase (χ : Z (count G 3)) (z : Param (Extension G χ)) : ℂ :=
  Gowers.cube (Reflect.same (adjustment G χ))
    (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1)

def coverCube (f : G.Space → ℂ) (χ : Z (count G 3)) (z : Param (Extension G χ)) : ℂ :=
  Gowers.cube (Reflect.same (rawMode G f χ))
    (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1)

end Cyclic.Sharp.Vertical
