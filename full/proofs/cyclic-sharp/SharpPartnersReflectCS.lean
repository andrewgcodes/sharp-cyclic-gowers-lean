import SharpPartnersReflectPair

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

variable {t : Four G → ℂ} {i : Fin 4}

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant] in
lemma pair_off (m : Measure G) (i : Fin 4) (t : Four G → ℂ) (F : Family G) (u : Three G) :
    pair m i t (off F i) u = (↑(‖faceMean m i t F u‖^2) : ℂ) := by
  have h₁ : Gowers.face i (off F i) = Gowers.face i F := Gowers.face_erase i F
  have h₂ : Gowers.face i (onFace (off F i) i) = Gowers.face i F := Gowers.face_erase_insert i F
  simp only [pair,faceMean,part,h₁,h₂,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant] in
lemma pair_on (m : Measure G) (i : Fin 4) (t : Four G → ℂ) (F : Family G) (u : Three G) :
    pair m i t (onFace F i) u = (↑(‖faceMean m i t (onFace F i) u‖^2) : ℂ) := by
  have h : onFace (onFace F i) i = onFace F i := by funext v; simp [onFace]
  simp only [pair,h,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem positive_off (hp : Star.Base m p) (hT : Phase T) (ht : Factor T i t) (hF : Masked p F) :
    mixed m T (off F i) = (↑(∫ u, ‖faceMean m i t F u‖^2 ∂shared m) : ℂ) := by
  rw [(pair_formula hp hT ht (hF.off i)).2]
  simp only [pair_off,integral_complex_ofReal]

theorem positive_on (hp : Star.Base m p) (hT : Phase T) (ht : Factor T i t) (hF : Masked p F) :
    mixed m T (onFace F i) =
      (↑(∫ u, ‖faceMean m i t (onFace F i) u‖^2 ∂shared m) : ℂ) := by
  rw [(pair_formula hp hT ht (hF.onFace i)).2]
  simp only [pair_on,integral_complex_ofReal]

lemma mean_l2 (hp : Star.Base m p) (hT : Phase T) (ht : Factor T i t) (hF : Masked p F) :
    MemLp (faceMean m i t F) (ENNReal.ofReal 2) (shared m) := by
  have h := (pair_formula hp hT ht (hF.off i)).1.norm
  simp only [pair_off,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm] at h
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  exact (memLp_two_iff_integrable_sq_norm (mean_meas hF ht.1 i).aestronglyMeasurable).mpr h

lemma cs {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) μ) (hg : MemLp g (ENNReal.ofReal 2) μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖^2 ≤
      (∫ x, ‖f x‖^2 ∂μ) * ∫ x, ‖g x‖^2 ∂μ := by
  have h₁ := norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))
  simp only [norm_mul,Complex.norm_conj] at h₁
  have h₂ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h₂
  apply (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem reflect (hp : Star.Base m p) (hT : Phase T) (hF : Masked p F) (i : Fin 4) :
    ‖mixed m T F‖^2 ≤ ‖mixed m T (off F i)‖ * ‖mixed m T (onFace F i)‖ := by
  obtain ⟨t,ht,_,hs⟩ := hT.split i
  have h : Factor T i t := ⟨ht,hs⟩
  rw [(pair_formula hp hT h hF).2,positive_off hp hT h hF,positive_on hp hT h hF]
  have hnn (g : Three G → ℂ) : 0 ≤ ∫ u, ‖g u‖^2 ∂shared m :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hnn _),Real.norm_of_nonneg (hnn _)]
  exact cs (mean_l2 hp hT h hF) (mean_l2 hp hT h (hF.onFace i))

#print axioms mean_l2
#print axioms positive_off
#print axioms reflect

end Cyclic.Sharp.Reflect
end
