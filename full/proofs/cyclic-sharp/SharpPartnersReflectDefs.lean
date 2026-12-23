import SharpPartnersCutAmplitude
import Mathlib.Data.Fin.VecNotation

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

abbrev Vtx := Finset (Fin 4)
abbrev Family (G : Type) := Vtx → G → ℂ

variable {G : Type}

def dirs (z : Param G) : Fin 4 → G := ![z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
def others (i : Fin 4) (z : Param G) : Three G :=
  (dirs z (i.succAbove 0),dirs z (i.succAbove 1),dirs z (i.succAbove 2))

def off (F : Family G) (i : Fin 4) : Family G := fun v => F (v.erase i)
def onFace (F : Family G) (i : Fin 4) : Family G := fun v => F (insert i v)
def same (f : G → ℂ) : Family G := fun _ => f
def atBase (f : G → ℂ) (B : Set G) : Family G :=
  fun v => if v = ∅ then B.indicator f else f

variable [AddCommGroup G]

def vertex (z : Param G) (v : Vtx) := Gowers.vertex (dirs z) z.1 v

def integrand (T : Param G → ℂ) (F : Family G) (z : Param G) :=
  T z * Gowers.cube F (dirs z) z.1

def internal (B : Set G) := {z : Param G | ∀ v, vertex z v ∈ B}
def edge (B : Set G) (i : Fin 4) := {z : Param G | z.1 ∈ B ∧ z.1+dirs z i ∈ B}

variable [MeasurableSpace G]

/-- The same face phase is used at the two independently sampled bases. -/
structure Phase (T : Param G → ℂ) : Prop where
  meas : Measurable T
  unit : ∀ z, ‖T z‖ = 1
  split : ∀ i : Fin 4, ∃ t : Four G → ℂ,
    Measurable t ∧ (∀ u, ‖t u‖ = 1) ∧
    ∀ z, T z = t (z.1,others i z) * conj (t (z.1+dirs z i,others i z))

def mixed (m : Measure G) (T : Param G → ℂ) (F : Family G) :=
  ∫ z, integrand T F z ∂law m

structure Masked (p : G → ℝ) (F : Family G) : Prop where
  meas : ∀ v, Measurable (F v)
  bound : ∀ v x, ‖F v x‖ ≤ (p x)^(5/16:ℝ)

end Cyclic.Sharp.Reflect
end
