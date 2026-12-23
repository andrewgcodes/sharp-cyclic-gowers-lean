import SharpGowersOverlapTensor

/-! The side maximum and the compact-direction lower bound. The complex
signal need only agree in modulus with the autocorrelation. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
  [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
  {μ : Measure Y} {ν : Measure T} [SFinite μ] [IsProbabilityMeasure ν]
  [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
  {f : Y × T → ℂ} {k : (Y × T) → (Y × T) → ℂ} {D : Set (Y × T)} {R ρ ε : ℝ}

attribute [local instance] prod_measurableAdd

theorem side_max {g : Y × T → ℂ} (hg : MemLp g 2 (μ.prod ν)) (y : Y) :
    (∫ t, ‖ac (μ.prod ν) g (y,t)‖^2 ∂ν) ≤ ∫ t, ‖ac (μ.prod ν) g (0,t)‖^2 ∂ν := by
  let σ : T →+ Y × T := AddMonoidHom.mk' (fun t => (0,t)) (by intro a b; simp)
  have hσ : Measurable σ := measurable_const.prodMk measurable_id
  have h := coset_max (ν := ν) hσ hg (y,0)
  have he (t : T) : (y,(0:T)) + σ t = (y,t) := by
    change (y+0,0+t) = (y,t); simp
  simp only [he] at h
  exact h

theorem side_max_of_norm {g U : Y × T → ℂ} (hg : MemLp g 2 (μ.prod ν))
    (he : ∀ z, ‖U z‖ = ‖ac (μ.prod ν) g z‖) (y : Y) :
    (∫ t, ‖U (y,t)‖^2 ∂ν) ≤ ∫ t, ‖U (0,t)‖^2 ∂ν := by
  simp only [he]
  exact side_max hg y

def Autocorrelations (m : Measure E) (K : E → E → ℂ) : Prop :=
  ∀ᵐ q ∂m.prod m, ∃ g : E → ℂ, MemLp g 2 m ∧ ∀ z, ‖S m K z q‖ = ‖ac m g z‖

theorem scalar_max (h : Dominated (μ.prod ν) f k)
    (ha : Autocorrelations (μ.prod ν) k) (y : Y) :
    (∫ t, s (μ.prod ν) k (y,t)^2 ∂ν) ≤ ∫ t, s (μ.prod ν) k (0,t)^2 ∂ν := by
  apply side_le h
  filter_upwards [ha] with q hq
  obtain ⟨g,hg,he⟩ := hq
  exact side_max_of_norm (U := fun z => S (μ.prod ν) k z q) hg he y

theorem restrict_autocorr (h : Dominated (μ.prod ν) f k)
    (ha : Autocorrelations (μ.prod ν) k)
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hD : MeasurableSet D) (hfin : (μ.prod ν) D ≠ ⊤) (hsize : (μ.prod ν).real D ≤ R)
    (hfib : ∀ᵐ y ∂μ, Restriction.fibre ν D y = 0 ∨ ρ ≤ Restriction.fibre ν D y)
    (hc : ε ≤ ‖pairing (μ.prod ν) k D‖) :
    ρ*ε^2/R^4 ≤ ∫ q, ∫ t, ‖S (μ.prod ν) k (0,t) q‖^2 ∂ν ∂(μ.prod ν).prod (μ.prod ν) := by
  rw [← side_fubini h 0]
  exact restrict h hR hρ hε hD hfin hsize hfib hc (Eventually.of_forall (scalar_max h ha))

#print axioms side_max
#print axioms restrict_autocorr
end Cyclic.Sharp.Overlap
