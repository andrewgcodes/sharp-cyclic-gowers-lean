import SharpGowersMatrixLaw

/-!
A unit-bounded family of vectors with stationary squared overlaps gives a
four-point coupling. The reference measure may have infinite mass, and the
Hilbert space need not be separable. The weaker statement of measurability
needed by the proof is given in coupling_weak.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Cyclic.Sharp.MatrixCoeff
open Euclid
set_option autoImplicit false

variable {X E : Type} [AddCommGroup X] [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ} {w : X → ℝ}

theorem coupling_weak [MeasurableAdd₂ X] [MeasurableNeg X] [MeasurableSingletonClass X]
    (m : Measure X) [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (hw : Measurable w) (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) (hs : eps n ≤ ∫ x, w x ^ 2 ∂m)
    (u : X → E) (hu : ∀ y, Measurable fun s => ⟪u s,y⟫_ℂ) (hb : ∀ x, ‖u x‖ ≤ 1)
    (he : ∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) :
    Coupling (law m w) (fourLaw m w) (8*n) := by
  have hl := law_subprob hi h0 hm
  let _ := finite_of_subprob hl
  have ht := matrix hl hw h0 h1 hu hb he
  have hmean : eps n ≤ ∫ x, w x ∂law m w := by
    rw [law_integral hw h0]
    simpa only [sq] using hs
  have hn : 0 ≤ eps n := by unfold eps; positivity
  have htri := (pow_le_pow_left₀ hn hmean 4).trans ht
  apply couple_of_mass hw hi h0 h1 hm
  apply le_trans _ (triangle_to_four hw hi h0 h1 hm)
  have hpow := pow_le_pow_left₀ (pow_nonneg hn _) htri 2
  rw [show eps (8*n) = (eps n ^ 4)^2 by
    unfold eps
    rw [← pow_mul,div_pow,one_pow,← pow_mul,Nat.mul_comm 8]]
  exact hpow

theorem coupling [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X]
    [T2Space X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace E] [BorelSpace E]
    (m : Measure X) [m.IsAddHaarMeasure] [SigmaFinite m]
    (hw : Measurable w) (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) (hs : eps n ≤ ∫ x, w x ^ 2 ∂m)
    (u : X → E) (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1)
    (he : ∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) :
    ∃ ν : Measure (Four X),
      Coupling (m.withDensity (fun x => ENNReal.ofReal (w x))) ν (8*n) := by
  have hwk (y : E) : Measurable fun s => ⟪u s,y⟫_ℂ :=
    (show Continuous (fun v : E => ⟪v,y⟫_ℂ) from continuous_id.inner continuous_const).measurable.comp hu
  exact ⟨_,coupling_weak m hw hi h0 h1 hm hs u hwk hb he⟩

#print axioms coupling_weak
#print axioms coupling
end Cyclic.Sharp.MatrixCoeff
