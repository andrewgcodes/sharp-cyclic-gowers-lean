import SharpNetworkGCSDefs

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

abbrev Family4 (d : ℕ) := Finset (Fin 4) → Vec d → ℂ

def lowerFace (H : Family4 d) (i : Fin 4) : Family d :=
  fun w => H (w.map i.succAboveEmb)

def upperFace (H : Family4 d) (i : Fin 4) : Family d :=
  fun w => H (insert i (w.map i.succAboveEmb))

def paired (F G : Family d) (t : Vec d) : Family d :=
  fun w x => F w x * conj (G w (x+t))

def pairPhase (θ₁ θ₂ : Phases d) (B₂ : Corner → Vec d → Vec d → ℝ)
    (t : Vec d) : Phases d :=
  fun w n => θ₁ w n * conj (θ₂ w n * Gowers.e (B₂ w t (castZ n)))

def PairCondition (M : IMat d) (B : Vec d → Vec d → ℝ) (F G : Family d) : Prop :=
  ∃ (M₁ M₂ : Corner → IMat d) (B₁ B₂ : Corner → Vec d → Vec d → ℝ) (θ₁ θ₂ : Phases d),
    (∀ w, Conditions (M₁ w) (B₁ w) (θ₁ w) (F w)) ∧
    (∀ w, Conditions (M₂ w) (B₂ w) (θ₂ w) (G w)) ∧
    (∀ w, M₁ w - M₂ w = M) ∧ (∀ w, B₁ w - B₂ w = B) ∧
    ∀ t, Affine (pairPhase θ₁ θ₂ B₂ t)

def mean4 (H : Family4 d) : ℂ :=
  ∫ h : Fin 4 → Torus d, ∫ x,
    Gowers.cube H (fun j => Ext.rep (h j)) (Ext.rep x) ∂haar d ∂steps 4 d

end Cyclic.Sharp.Twist
end
