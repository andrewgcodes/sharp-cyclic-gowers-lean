import SharpPartnersBridgeSignal

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {f : G → ℂ} {T : Param G → ℂ} {F : Family G}

variable {J : Signal.Integrand G} {B C : Set G} {Φ : Param G → ℂ} {δ : ℝ}

def maskBoth (B C : Set G) := {z : Param G | z.1 ∈ B ∧ z.1 + dirs z 2 ∈ C}

def pinned (J : Signal.Integrand G) (B : Set G) (u : Three G) (x : G) :=
  B.indicator (J u.2.2 (u.1,u.2.1)) x

def join (J : Signal.Integrand G) (B C : Set G) (u : (G × G) × Three G) :=
  pinned J B u.2 u.1.1 * conj (pinned J C u.2 u.1.2)

def sectionMean (m : Measure G) (J : Signal.Integrand G) (B : Set G) (u : Three G) :=
  ∫ x, pinned J B u x ∂m

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant] in
lemma join_measurable (h : Signal.Frame m f J) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Measurable (join J B C) := by
  have h₁ (v : (G × G) × Three G → G) (hv : Measurable v) {X : Set G} (hX : MeasurableSet X) :
      Measurable (fun u => pinned J X u.2 (v u)) := by
    have hu := h.joint.comp (show Measurable
      (fun u : (G × G) × Three G => ((u.2.2.2,u.2.1,u.2.2.1),v u)) by fun_prop)
    exact hu.indicator (hv hX)
  exact (h₁ (fun u => u.1.1) (by fun_prop) hB).mul
    (Complex.continuous_conj.measurable.comp (h₁ (fun u => u.1.2) (by fun_prop) hC))

omit [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace G] in
lemma join_eq (B C : Set G)
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J a (h,k) x * conj (J a (h,k) (x+z))) :
    join J B C ∘ split 2 = (maskBoth B C).indicator Φ := by
  funext z
  rcases z with ⟨x,h,k,z,a⟩
  change B.indicator (J a (h,k)) x * conj (C.indicator (J a (h,k)) (x+z)) = _
  by_cases hx : x ∈ B <;> by_cases hz : x+z ∈ C
  · rw [Set.indicator_of_mem (show (x,h,k,z,a) ∈ maskBoth B C from ⟨hx,hz⟩),
      Set.indicator_of_mem hx,Set.indicator_of_mem hz,he]
  · rw [Set.indicator_of_notMem (show (x,h,k,z,a) ∉ maskBoth B C from fun h => hz h.2),
      Set.indicator_of_notMem hz,map_zero,mul_zero]
  · rw [Set.indicator_of_notMem (show (x,h,k,z,a) ∉ maskBoth B C from fun h => hx h.1),
      Set.indicator_of_notMem hx,zero_mul]
  · rw [Set.indicator_of_notMem (show (x,h,k,z,a) ∉ maskBoth B C from fun h => hx h.1),
      Set.indicator_of_notMem hx,zero_mul]

omit [MeasurableAdd₂ G] [MeasurableNeg G] [AddCommGroup G] [m.IsAddLeftInvariant] in
lemma join_mean (m : Measure G) [SFinite m] (J : Signal.Integrand G) (B C : Set G)
    (u : Three G) : (∫ xy, join J B C (xy,u) ∂m.prod m) =
    sectionMean m J B u * conj (sectionMean m J C u) := by
  rw [sectionMean,sectionMean,← integral_conj,← integral_prod_mul]
  rfl

omit [MeasurableNeg G] in
theorem reflected_integral (h : Signal.Frame m f J) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hi : Integrable Φ (law m))
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J a (h,k) x * conj (J a (h,k) (x+z))) :
    Integrable (fun u => sectionMean m J B u * conj (sectionMean m J C u)) (shared m) ∧
      (∫ u in maskBoth B C, Φ u ∂law m) =
      ∫ u, sectionMean m J B u * conj (sectionMean m J C u) ∂shared m := by
  have hs := split_preserving m 2
  have hm := join_measurable h hB hC
  have hmeas : MeasurableSet (maskBoth B C) :=
    (measurable_fst hB).inter ((measurable_fst.add (measurable_dir 2)) hC)
  have h₁ : Integrable (join J B C) ((m.prod m).prod (m.prod (m.prod m))) :=
    (hs.integrable_comp hm.aestronglyMeasurable).mp
      ((join_eq B C he).symm ▸ (hi.indicator hmeas))
  constructor
  · have h₂ := h₁.integral_prod_right
    simp_rw [join_mean] at h₂
    exact h₂
  · rw [← integral_indicator hmeas,← join_eq B C he,Function.comp_def,
      ← integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable,hs.map_eq,
      splitLaw,shared,integral_prod_symm _ h₁]
    simp_rw [join_mean]

#print axioms reflected_integral


lemma polarization (x y : ℂ) (δ : ℝ) :
    2*δ * (x * conj y).re ≤ (x*conj x).re + δ^2 * (y*conj y).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (x.re - δ*y.re),sq_nonneg (x.im-δ*y.im)]

omit [MeasurableNeg G] in
lemma reflection_cross (h : Signal.Frame m f J) (hB : MeasurableSet B)
    (hi : Integrable Φ (law m))
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J a (h,k) x * conj (J a (h,k) (x+z))) (δ : ℝ) :
    2*δ * Star.signed m Φ B ≤ (∫ z in edge B 2, Φ z ∂law m).re + δ^2*(∫ z, Φ z ∂law m).re := by
  have h₁ := reflected_integral h hB MeasurableSet.univ hi he
  have h₂ := reflected_integral h hB hB hi he
  have h₃ := reflected_integral h MeasurableSet.univ MeasurableSet.univ hi he
  have hb : maskBoth B Set.univ = Prod.fst ⁻¹' B := by ext; simp [maskBoth]
  have hu : maskBoth (G := G) Set.univ Set.univ = Set.univ := by ext; simp [maskBoth]
  rw [hb] at h₁
  rw [hu,Measure.restrict_univ] at h₃
  rw [Star.signed,h₁.2,show edge B 2 = maskBoth B B from rfl,h₂.2,h₃.2]
  have cover := integral_mono
    ((Complex.reCLM.integrable_comp h₁.1).const_mul (2*δ))
    ((Complex.reCLM.integrable_comp h₂.1).add ((Complex.reCLM.integrable_comp h₃.1).const_mul (δ^2)))
    (fun u => polarization (sectionMean m J B u) (sectionMean m J Set.univ u) δ)
  simp only [Pi.add_apply] at cover
  rw [integral_add (Complex.reCLM.integrable_comp h₂.1)
    ((Complex.reCLM.integrable_comp h₃.1).const_mul (δ^2)),integral_const_mul,
    integral_const_mul,Complex.reCLM.integral_comp_comm h₁.1,
    Complex.reCLM.integral_comp_comm h₂.1,Complex.reCLM.integral_comp_comm h₃.1] at cover
  exact cover

#print axioms reflection_cross

end Cyclic.Sharp.Reflect
end
