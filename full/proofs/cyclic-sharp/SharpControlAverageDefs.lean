import SharpLinkSignal
import SharpDenomPrimitive

/-! Sixfold averaging of the retained signal in passive directions.
All arguments to signal and projected are on the real cover. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)

def slide (G : Model d) (i : Primitive (count G 1) s) (t : Torus s) : Cover G :=
  (i.re ((6:ℝ) • Ext.rep t),0)

def projected (x : Cover G) : ℂ :=
  ∫ t : Torus s, p.signal (x + (i.re ((6:ℝ) • Ext.rep t),0)) ∂haar s

def projectedEnergy : ℝ :=
  ∫ x, ‖p.projected i (Ext.sectionRep x)‖^2 ∂Ext.μ (M G χ)

structure Flat : Prop where
  passive : i.K ≤ (Mrat G χ).ker
  middle : ∀ z ∈ i.K, ∀ l ∈ p.span, ∀ y, form G l z y = 0
  top : ∀ z ∈ i.K, ∀ y, obstructionRat G χ p.origin z y = 0

def activeLabel (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ)) (x : Cover G) :=
  (U.extEquiv (Ext.lift (M G χ) x)).1.label

def trunc (S : Finset (MidFreq G)) (x : Cover G) :=
  if activeLabel G χ U x ∈ S then p.projected i x else 0

end Cyclic.Sharp.Vertical.Packet
