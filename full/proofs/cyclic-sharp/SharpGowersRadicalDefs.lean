import SharpGowersSection
import SharpDescentFibreDefs
import SharpShortBessel

/-! A measurable choice of lifts of a torus in the abelian extension,
and the two compatible normalizations of its three-face integral. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
variable {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}
open Gowers (delta)


def square (Q : Cover d m → ℂ) (q : Ext M × Ext M) :=
  delta (Ext.sectionRep q.1) (delta (Ext.sectionRep q.2) Q)

def row (M : Mat d m) (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (z : Torus t) (q : Ext M × Ext M) :=
  sectionMean M Q (v z) (Ext.sectionRep q.1) (Ext.sectionRep q.2)

def spectrum (M : Mat d m) (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (q : Ext M × Ext M) (k : Z t) :=
  (UnitAddTorus.mFourierCoeff (fun z => row M Q v z q) k).re

structure Radial (M : Mat d m) (P : Z d → Cover d m → ℝ) (Q : Cover d m → ℂ)
    (v : Torus t → Cover d m) : Prop extends Data M P Q where
  measurable : Measurable v
  add : ∀ y z, Ext.lift M (v (y+z)) = Ext.lift M (v y) + Ext.lift M (v z)
  compatible : ∀ y z a c x, delta a (delta c Q) (x + v (y+z)) =
    delta a (delta c Q) (x + v y + v z)

def modulated (v : Torus t → Cover d m) (b : Torus t → Cover d m → ℝ)
    (Q : Cover d m → ℂ) (z : Torus t) (x : Cover d m) :=
  Gowers.e (b z x) * delta (v z) Q x

def correctedK (M : Mat d m) (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (b : Torus t → Cover d m → ℝ) (z : Torus t) (x : Ext M) :=
  modulated v b Q z (Ext.sectionRep x)

structure Gauge (M : Mat d m) (Q : Cover d m → ℂ) (v : Torus t → Cover d m)
    (b : Torus t → Cover d m → ℝ) : Prop where
  measurable : Measurable (Function.uncurry b)
  add : ∀ z x y, b z (x+y) = b z x + b z y
  shift : ∀ z n x, delta (v z) Q (x+lattice M n) =
    Gowers.e (-b z (lattice M n)) * delta (v z) Q x

structure FibreBound (M : Mat d m) (Q : Cover d m → ℂ) : Prop where
  sum : ∀ a, Summable fun l => ‖value M Q (Ext.mk M a l)‖^2
  bound : ∀ a, (∑' l, ‖value M Q (Ext.mk M a l)‖^2) ≤ 1

theorem Radial.S_norm (h : Radial M P Q v) (z : Torus t) (q : Ext M × Ext M) :
    ‖row M Q v z q‖ = ‖Signal.S (Ext.μ M) (J Q) (Ext.lift M (v z)) q‖ := by
  simpa only [Ext.lift_sectionRep] using! h.toData.S_lifts (v z) (Ext.sectionRep q.1) (Ext.sectionRep q.2)

end Cyclic.Sharp.Lifted
