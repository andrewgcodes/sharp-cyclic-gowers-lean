import SharpCoordExtGroup
import SharpShortStability

/-! Thickening in horizontal torus directions. The algebraic input
only requires that internal parallelograms have no label wrap. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory UnitAddTorus Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {d m : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

abbrev Vtx := Finset (Fin 3)
abbrev Params (G : Type) := (Fin 3 → G) × G
abbrev paramMeasure {G : Type} [MeasurableSpace G] (μ : Measure G) : Measure (Params G) :=
  (Measure.pi (fun _ : Fin 3 => μ)).prod μ

def event (D : Set (Ext M)) : Set (Params (Ext M)) :=
  {q | ∀ w : Vtx, Gowers.vertex q.1 q.2 w ∈ D}

def count (M : Matrix (Fin m) (Fin d) ℤ) (D : Set (Ext M)) : ℝ :=
  (paramMeasure (Ext.μ M)).real (event D)

def NoWrap (D : Set (Ext M)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D, x+y = u+v →
    x.label + y.label = u.label + v.label

def Active (M : Matrix (Fin m) (Fin d) ℤ) (r : ℕ) : Prop :=
  ∀ i j, r ≤ j.val → M i j = 0

def Narrow (D : Set (Ext M)) (r : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i : Fin d, i.val < r →
    |Ext.rep x.base i - Ext.rep y.base i| ≤ 1/10

def Labels (D : Set (Ext M)) (a : Torus d) := {l : Z m | Ext.mk M a l ∈ D}

def Size (n : ℕ) (D : Set (Ext M)) : Prop :=
  ∀ a, (Labels D a).ncard ≤ 2^n

def ThickSet (C n : ℕ) (D : Set (Ext M)) : Prop :=
  ∃ W : Finset (Z d), rank W ≤ C*n ∧
    ∀ {s : ℕ} (ι : Torus s →+ Torus d), Measurable ι →
      (∀ w ∈ W, ∀ t, mFourier w (ι t) = 1) →
      ∃ B ⊆ D, MeasurableSet B ∧ eps (C*n) ≤ (Ext.μ M).real B ∧
        ∀ x ∈ B, eps (C*n) ≤ (haar s).real {t | Ext.mk M (x.base + ι t) x.label ∈ B}

def Statement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (D : Set (Ext M)),
    2 ≤ n → MeasurableSet D → (Ext.label '' D).Finite → Size n D →
      NoWrap D → eps n ≤ count M D → ThickSet C n D

def ActiveStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (D : Set (Ext M)),
    2 ≤ n → MeasurableSet D → (Ext.label '' D).Finite → Size n D →
      Active M r → Narrow D r → eps n ≤ count M D →
      ∃ W : Finset (Z d), rank W ≤ C*n ∧
        ∀ {s : ℕ} (ι : Torus s →+ Torus d), Measurable ι →
          (∀ t i, i.val < r → ι t i = 0) → (∀ w ∈ W, ∀ t, mFourier w (ι t) = 1) →
          ∃ B ⊆ D, MeasurableSet B ∧ eps (C*n) ≤ (Ext.μ M).real B ∧
            ∀ x ∈ B, eps (C*n) ≤ (haar s).real {t | x + Ext.mk M (ι t) 0 ∈ B}

end Cyclic.Sharp.Thick
end
