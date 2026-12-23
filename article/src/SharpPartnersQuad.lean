import SharpPartnersQuadCells

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false
namespace QuadratureProof
open scoped Pointwise
variable {d n R m : ℕ} {p : E d → ℝ}


def joint (p : E d → ℝ) (u : Three (E d)) := dens p u.1 u.2.1 u.2.2

lemma joint_continuous (hc : Continuous p) : Continuous (joint p) := by
  unfold joint dens triple
  fun_prop

lemma joint_nonneg (hp : ∀ x, 0 ≤ p x) (u : Three (E d)) : 0 ≤ joint p u := by
  unfold joint dens triple
  exact le_min (le_min (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))
      (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)))
    (le_min (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))
      (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)))

lemma joint_active (hp : ∀ x, 0 ≤ p x) (u : Three (E d)) (hu : joint p u ≠ 0) :
    p u.1 ≠ 0 ∧ p u.2.1 ≠ 0 ∧ p u.2.2 ≠ 0 := by
  have h : 0 < p u.1 * p u.2.1 * p u.2.2 :=
    (lt_of_le_of_ne (joint_nonneg hp u) (Ne.symm hu)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨fun e => h.ne' (by rw [e,zero_mul,zero_mul]),
    fun e => h.ne' (by rw [e,mul_zero,zero_mul]),fun e => h.ne' (by rw [e,mul_zero])⟩

lemma joint_support (hs : HasCompactSupport p) (hp : ∀ x, 0 ≤ p x) :
    HasCompactSupport (joint p) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.isCompact.prod (hs.isCompact.prod hs.isCompact))
  intro u hu
  obtain ⟨h₁,h₂,h₃⟩ := joint_active hp u hu
  exact ⟨subset_tsupport p h₁,subset_tsupport p h₂,subset_tsupport p h₃⟩

lemma joint_integral (hc : Continuous p) (hs : HasCompactSupport p) (hp : ∀ x, 0 ≤ p x) :
    (∫ z, joint p z) = (∫ x, ∫ y, ∫ z, dens p x y z) := by
  have hi : Integrable (joint p) := (joint_continuous hc).integrable_of_hasCompactSupport
    (joint_support hs hp)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [Measure.volume_eq_prod (E d) (E d)] at hx ⊢
  exact integral_prod _ hx

lemma sum1_limit (hc : Continuous p) (hs : HasCompactSupport p)
    (hz : ∀ m : ℕ, 0 < m → ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0) :
    Tendsto (sum1 p R) atTop (𝓝 (∫ x, p x)) :=
  limit hc hs (tile d R) grid mesh (fun m => (m:ℝ)^d)
    (fun _ _ => by positivity) (fun _ => cell) hz (fun _ => dist_mesh)

lemma sum3_limit (hc : Continuous p) (hs : HasCompactSupport p) (hp : ∀ x, 0 ≤ p x)
    (hz : ∀ m : ℕ, 0 < m → ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0) :
    Tendsto (sum3 p R) atTop (𝓝 (∫ x, ∫ y, ∫ z, dens p x y z)) := by
  let s := fun m => tile d R m ×ˢ tile d R m ×ˢ tile d R m
  have h₀ (m : ℕ) (hm : 0 < m) (i : Three (Z d)) (h : i ∉ s m) :
      joint p (cubeMesh m i) = 0 := by
    by_contra he
    obtain ⟨h₁,h₂,h₃⟩ := joint_active hp _ he
    exact h (Finset.mem_product.mpr ⟨by_contra (fun ha => h₁ (hz m hm _ ha)),
      Finset.mem_product.mpr ⟨by_contra (fun ha => h₂ (hz m hm _ ha)),
        by_contra (fun ha => h₃ (hz m hm _ ha))⟩⟩)
  rw [← joint_integral hc hs hp]
  have h := limit (joint_continuous hc) (joint_support hs hp) s cubeGrid cubeMesh
    (fun m => ((m:ℝ)^d)^3) (fun _ _ => by positivity)
    (fun _ => cubeCell) h₀ (fun _ => dist_cubeMesh)
  unfold sum3
  simpa only [s,Finset.sum_product, joint,cubeMesh] using h

#print axioms sum3_limit
end QuadratureProof

open QuadratureProof

/-- Riemann sums on a common finite tile for the density and its triple
minimum. Endpoints of the tile need no boundary correction. -/
theorem quadrature : Quadrature := by
  intro d p hc hs hp
  obtain ⟨R,hR⟩ := radius_bound hs
  have hz (m : ℕ) (hm : 0 < m) (i : Z d) (hi : i ∉ tile d R m) :
      p (mesh m i) = 0 := by
    by_contra h
    exact hi (tile_mem hm (hR _ h))
  exact ⟨R,sum1_limit hc hs hz,sum3_limit hc hs hp hz,hz⟩

#print axioms quadrature

end Cyclic.Sharp.Euclid
end
