import OrdersDescentVariance
import OrdersDescentSpectrum
import OrdersCoordAffine

/-! Uniform control of sampled Fourier mass. The exceptional set is chosen
before the spectral set, and may be used simultaneously for all subspaces. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Finset
open Cyclic.Sharp (Torus Z haar rationalMass rat)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Concentration
variable {r : ℕ} {X Y Ω : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [FirstCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] [MeasurableSpace Y]

theorem simultaneous_spectrum (m : Measure X) [IsProbabilityMeasure m]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : ℕ → Y → Ω → X) (hm : ∀ n, Measurable (Function.uncurry (b n)))
    (h₁ : ∀ n x, MeasurePreserving (b n x) μ m)
    (h₂ : ∀ i j, i ≠ j → ∀ x, MeasurePreserving
      (fun p => (b i x p,b j x p)) μ (m.prod m))
    (F : Torus r × X → ℂ) (hF : Continuous F) (hb : ∀ y, ‖F y‖ ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, 0 < P ∧ ∀ M : ℕ, P ≤ M → ∀ [NeZero M],
      ∃ Bad : Y × Ω → Prop, MeasurableSet {z | Bad z} ∧
        (∀ x, μ.real {p | Bad (x,p)} ≤ ε) ∧
        ∀ x p, ¬Bad (x,p) → ∀ B : Set (Z r),
          (𝔼 n : ZMod M, restricted F B (b n.val x p)) ≤ (∫ y, restricted F B y ∂m) + ε := by
  obtain ⟨S,hS⟩ := uniform_tail F hF (half_pos he)
  let g := fun T : S.powerset => finiteMass F T.val
  obtain ⟨P,hP,H⟩ := simultaneous m μ b hm h₁ h₂ g
    (fun T => (finite_cont F hF T.val).measurable) (fun T => finite_bound F hF hb T.val)
    he (half_pos he)
  refine ⟨P,hP,?_⟩
  intro M hM _
  obtain ⟨Bad,hBad,hmass,hok⟩ := H M hM
  refine ⟨Bad,hBad,hmass,?_⟩
  intro x p hp B
  let T : S.powerset := ⟨S.filter (· ∈ B), mem_powerset.mpr (filter_subset _ _)⟩
  have hsmall (y) : restricted F B y ≤ g T y + ε/2 :=
    sub_le_iff_le_add'.mp ((restricted_tail F hF S B y).trans (hS y))
  have ht : (∫ y, g T y ∂m) ≤ (∫ y, restricted F B y ∂m) :=
    integral_mono ((finite_cont F hF T.val).integrable_of_hasCompactSupport (.of_compactSpace _))
      (restricted_integrable F hF hb m B) (finite_below F hF S B)
  refine (expect_le_expect (s := univ) (fun n _ => hsmall (b (ZMod.val (n : ZMod M)) x p))).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  linarith only [ht,hok x p hp T]

#print axioms simultaneous_spectrum
end Concentration
namespace Model
variable {d : ℕ}

theorem sample_mass (G : Model d) {r : ℕ} (F : Torus r × G.Space → ℂ)
    (hF : Continuous F) (hb : ∀ y, ‖F y‖ ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, 0 < P ∧ ∀ M : ℕ, P ≤ M → ∀ [NeZero M],
      ∃ Bad : G.Space × (Vec d × Vec d) → Prop, MeasurableSet {z | Bad z} ∧
        (∀ x, ((cellMeasure d).prod (cellMeasure d)).real {p | Bad (x,p)} ≤ ε) ∧
        ∀ x p, ¬Bad (x,p) → ∀ W : Submodule ℚ (VecQ r),
          (𝔼 n : ZMod M, rationalMass (fun z => F (z,
            G.leftAction (p.1 + (n.val:ℝ) • p.2) x)) W) ≤
            (∫ y, rationalMass (fun z => F (z,y)) W ∂G.haar) + ε := by
  let b := fun (n : ℕ) (x : G.Space) (p : Vec d × Vec d) =>
    G.leftAction (p.1 + (n:ℝ) • p.2) x
  have hm (n : ℕ) : Measurable (Function.uncurry (b n)) :=
    (G.continuous_action.comp (f := fun z : G.Space × Vec d × Vec d =>
      (z.2.1 + (n:ℝ) • z.2.2,z.1)) (by fun_prop)).measurable
  obtain ⟨P,hP,H⟩ := Concentration.simultaneous_spectrum G.haar
    ((cellMeasure d).prod (cellMeasure d)) b hm G.affine_single_preserving
    (fun _ _ h x => G.affine_pair_preserving h x x) F hF hb he
  refine ⟨P,hP,?_⟩
  intro M hM _
  obtain ⟨Bad,hBad,hμ,hgood⟩ := H M hM
  exact ⟨Bad,hBad,hμ,fun x p hp W => hgood x p hp {k | rat k ∈ W}⟩

#print axioms sample_mass
end Model
end Cyclic.Orders.Nil
end
