import SharpNetworkModeLift
import SharpPartnersConcentrationZip
import SharpDescentCoverIntegral

/-! Passive averages for the explicit active/passive splitting of the
abelian extension. Each label is taken at one of the five input parameters,
and the labels are added in ℤ, before any reduction of a vertex. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open Coord MeasureTheory
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (f : G.Space → ℂ) (χ : Z (count G 3)) (U : Split (M G χ))

abbrev Active := Ext U.active
abbrev Passive := Torus (count G 1 - (M G χ).rank)

def I : Star.Param (Ext U.active) → ℂ :=
  Star.conditional (haar (count G 1 - (M G χ).rank)) U.extEquiv.symm
    (coverPhase G χ) (cellMode G f χ)

def p : Ext U.active → ℝ :=
  Star.fibrePower (haar (count G 1 - (M G χ).rank)) U.extEquiv.symm (cellMode G f χ)

def activeAt {m r : ℕ} {N : Matrix (Fin m) (Fin r) ℤ} (z : Star.Param (Ext N)) :=
  Gowers.vertex (fun i => Ext.rep (Reflect.dirs z i).base) (Ext.rep z.1.base)

def labelAt {m r : ℕ} {N : Matrix (Fin m) (Fin r) ℤ} (z : Star.Param (Ext N)) :=
  Gowers.vertex (fun i => (Reflect.dirs z i).label) z.1.label

def passiveAt {s : ℕ} (z : Star.Param (Torus s)) :=
  Gowers.vertex (fun i => Ext.rep (Reflect.dirs z i)) (Ext.rep z.1)

def family (z : Star.Param (Ext U.active)) : Twist.Family4 (count G 1 - (M G χ).rank) :=
  fun w => Fmode G f χ U (activeAt z w) (labelAt z w)

theorem I_eq (z : Star.Param (Ext U.active)) :
    I G f χ U z =
      ∫ t, coverCube G f χ (Star.zip U.extEquiv.symm (z,t))
        ∂Star.law (haar (count G 1 - (M G χ).rank)) := by
  simp only [I,Star.conditional,coverCube_eq]

theorem p_eq (x : Ext U.active) :
    p G f χ U x =
      ∫ t, ‖cellMode G f χ (U.extEquiv.symm (x,t))‖^(16/5:ℝ)
        ∂haar (count G 1 - (M G χ).rank) := rfl

lemma p_nonneg (x : Ext U.active) : 0 ≤ p G f χ U x :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

#print axioms I_eq
end Cyclic.Sharp.Vertical.Mode
