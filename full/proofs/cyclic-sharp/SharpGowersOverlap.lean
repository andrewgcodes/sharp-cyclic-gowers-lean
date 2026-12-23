import SharpGowersOverlapPair

/-! A mixed lower bound on the full group passes to the scalar
restriction theorem via the L² norms of the shift variables. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}


def modulated (F : E → ℂ) (u : E → E → ℂ) (z x : E) :=
  u z x * (F x * conj (F (x+z)))

theorem of_modulation (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hi : Integrable (fun x => ‖F x‖^2) m) (hm : (∫ x, ‖F x‖^2 ∂m) ≤ 1)
    {u : E → E → ℂ} (hu : Measurable (Function.uncurry u)) (hh : ∀ z x, ‖u z x‖ = 1) :
    Conditions m F (modulated F u) := by
  refine ⟨hF,hb,hi,hm,?_,?_⟩
  · exact hu.mul ((hF.comp measurable_snd).mul (continuous_star.measurable.comp
      (hF.comp (measurable_snd.add measurable_fst))))
  · intro z x
    rw [modulated,norm_mul,hh,one_mul,norm_mul,Complex.norm_conj]

theorem Dominated.integral_S [SFinite m] [m.IsAddLeftInvariant] (h : Dominated m F K) :
    (∫ z, ∫ a, ∫ b, ‖S m K z (a,b)‖^2 ∂m ∂m ∂m) ≤ 1 := by
  apply le_trans _ h.s_total.2
  apply le_of_eq
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [s_square,integral_prod _ (h.S_sq_int z)]

theorem Dominated.integral_SB [SFinite m] [m.IsAddLeftInvariant] (h : Dominated m F K)
    (hB : MeasurableSet B) (hfin : m B ≠ ⊤) (z : E) :
    (∫ a, ∫ b, ‖SB m K B z (a,b)‖^2 ∂m ∂m) ≤ (Restriction.overlap m B z)^2 := by
  have he := h.SB_slice hB hfin z
  rwa [integral_prod _ (h.SB_sq_int hB z)] at he

section
variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
  [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
  {μ : Measure Y} {ν : Measure T} [SFinite μ] [IsProbabilityMeasure ν]
  [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
  {f : Y × T → ℂ} {k : (Y × T) → (Y × T) → ℂ} {D : Set (Y × T)} {R ρ ε : ℝ}

theorem restrict (h : Dominated (μ.prod ν) f k) (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hD : MeasurableSet D) (hfin : (μ.prod ν) D ≠ ⊤) (hsize : (μ.prod ν).real D ≤ R)
    (hfib : ∀ᵐ y ∂μ, Restriction.fibre ν D y = 0 ∨ ρ ≤ Restriction.fibre ν D y)
    (hc : ε ≤ ‖pairing (μ.prod ν) k D‖)
    (hside : ∀ᵐ y ∂μ, (∫ t, s (μ.prod ν) k (y,t)^2 ∂ν) ≤ ∫ t, s (μ.prod ν) k (0,t)^2 ∂ν) :
    ρ*ε^2/R^4 ≤ ∫ t, s (μ.prod ν) k (0,t)^2 ∂ν := by
  let _ : MeasurableAdd₂ (Y × T) := ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)⟩
  exact Restriction.restrict μ ν D _ _ hR hρ hε hD hfin hsize hfib (h.sb_measurable hD)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall (h.sb_le hD hfin)) h.s_total.1 (hc.trans (h.scalar_lower hD)) hside

end
#print axioms of_modulation
#print axioms Dominated.integral_S
#print axioms Dominated.integral_SB
#print axioms restrict
end Cyclic.Sharp.Overlap
