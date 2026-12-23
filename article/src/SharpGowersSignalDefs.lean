import SharpGowersOverlapDefs
import SharpCoordExtGroup
import CoordLift

/-! Three-face integrals on a section. We allow an arbitrary joint phase
in the correlation estimates. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Signal
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

abbrev Integrand (E : Type) := E → E × E → E → ℂ

def S (m : Measure E) (J : Integrand E) (z : E) (q : E × E) :=
  ∫ x, J z q x ∂m

def SB (m : Measure E) (J : Integrand E) (B : Set E) (z : E) (q : E × E) :=
  ∫ x in {x | x ∈ B ∧ x+z ∈ B}, J z q x ∂m

def pairing (m : Measure E) (J : Integrand E) (B : Set E) :=
  ∫ z, ∫ q, SB m J B z q * conj (S m J z q) ∂m.prod m ∂m

def envelope (F : E → ℂ) (z x : E) : ℂ := ↑(‖F x‖ * ‖F (x+z)‖)

structure Frame (m : Measure E) (F : E → ℂ) (J : Integrand E) : Prop where
  meas : Measurable F
  one : ∀ x, ‖F x‖ ≤ 1
  integrable : Integrable (fun x => ‖F x‖^2) m
  mass : (∫ x, ‖F x‖^2 ∂m) ≤ 1
  joint : Measurable (fun r : (E × E × E) × E => J r.1.1 r.1.2 r.2)
  bound : ∀ z q x, ‖J z q x‖ ≤ ‖Overlap.corners (envelope F z) (envelope F z) q x‖

end Cyclic.Sharp.Signal
end

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

abbrev Cover (d m : ℕ) := (Fin d → ℝ) × Z m
abbrev Mat (d m : ℕ) := Matrix (Fin m) (Fin d) ℤ

variable {M : Mat d m}

def lattice (M : Mat d m) (n : Z d) : Cover d m := (fun i => (n i:ℝ), M *ᵥ n)

def J (Q : Cover d m → ℂ) (z : Ext M) (q : Ext M × Ext M) (x : Ext M) :=
  Gowers.delta (Ext.sectionRep z)
    (Gowers.delta (Ext.sectionRep q.1) (Gowers.delta (Ext.sectionRep q.2) Q)) (Ext.sectionRep x)

def value (M : Mat d m) (Q : Cover d m → ℂ) (x : Ext M) := Q (Ext.sectionRep x)

structure Data (M : Mat d m) (P : Z d → Cover d m → ℝ) (Q : Cover d m → ℂ) : Prop where
  meas : Measurable Q
  one : ∀ x, ‖Q x‖ ≤ 1
  integrable : Integrable (fun x => ‖value M Q x‖^2) (Ext.μ M)
  mass : (∫ x, ‖value M Q x‖^2 ∂Ext.μ M) ≤ 1
  transform : ∀ n x, Q (x+lattice M n) = Gowers.e (P n x) * Q x
  degree : ∀ n x (h : Fin 3 → Cover d m), Coord.BoolPoly 2 (fun w => P n (Coord.affine x h w))

end Cyclic.Sharp.Lifted
