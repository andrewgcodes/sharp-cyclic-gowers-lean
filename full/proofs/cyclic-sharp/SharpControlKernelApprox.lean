import SharpControlKernelExact

/-!
# Approximation without losing invariance on the original lattice

A left-step chain can be replayed from any other point of the same
real fibre. Its length is unchanged and its terminal point lies on
the same real fibre. Thus an infimum of cones on the *source* quotient
retains fibre invariance. This matters when the real group map does
not descend to the original quotient.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
open scoped NNReal
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e} {ε K : ℝ}

def OnFibres (G : Model d) {A : Type} (φ : Vec d → Vec e) (f : G.Space → A) : Prop :=
  ∀ x y, φ x = φ y → f (G.project x) = f (G.project y)

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma cone_le {f u : G.Space → ℝ} (hf : OnFibres G φ f) (hK : 0 ≤ K)
    (hm : ∀ x z, u x ≤ f z + K * dist x z) (x y : Vec d) (he : φ x = φ y)
    (z : G.Space) : u (G.project x) ≤ f z + K * dist (G.project y) z := by
  obtain ⟨v,rfl⟩ := G.project_surjective z
  rw [G.dist_project,← sub_le_iff_le_add']
  apply le_mul_inf (G.costs_nonempty y v) hK
  rintro r ⟨w,hw,hv⟩
  let b := G.mul (G.inv y) x
  have hb : φ b = 0 := by unfold b;rw [h.mul,h.inv,he,J.inv_mul]
  have h1 : G.mul y b = x := G.mul_inv_cancel _ _
  have h2 : φ (G.mul w b) = φ w := by rw [h.mul,hb,J.mul_zero]
  have h3 := hw.translate b
  rw [h1] at h3
  have h4 := hm (G.project x) (G.project (G.mul w b))
  rw [hf _ _ h2,G.project_eq.mpr hv,G.dist_project] at h4
  exact (sub_le_iff_le_add'.mpr h4).trans (mul_le_mul_of_nonneg_left (G.dist_le_chain h3) hK)

lemma envelope {f : G.Space → ℝ} (hf : OnFibres G φ f) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ u : G.Space → ℝ, OnFibres G φ u ∧
      (∀ x y, |u x - u y| ≤ K * dist x y) ∧ ∀ x, |f x - u x| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  let L := 2/δ
  have hL : 0 ≤ L := by unfold L; positivity
  let c := fun x y => f y + L * dist x y
  have he (x : G.Space) : ∃ z, ∀ y, c x z ≤ c x y := by
    have hh : Continuous (c x) := hc.add (continuous_const.mul (continuous_const.dist continuous_id))
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (Set.nonempty_of_mem
      (Set.mem_univ x)) hh.continuousOn
    exact ⟨z,fun y => hz (Set.mem_univ y)⟩
  choose z hz using he
  let u := fun x => c x (z x)
  have hmin (x y : G.Space) : u x ≤ f y + L * dist x y := hz x y
  have h1 (x y : G.Space) : u x - u y ≤ L * dist x y := by
    have h' := hmin x (z y)
    unfold u c at *
    linarith only [h',mul_le_mul_of_nonneg_left (dist_triangle x y (z y)) hL]
  refine ⟨L,hL,u,?_,fun x y => ?_,fun x => ?_⟩
  · intro x y e
    exact le_antisymm (h.cone_le hf hL hmin x y e (z (G.project y)))
      (h.cone_le hf hL hmin y x e.symm (z (G.project x)))
  · have h' := h1 y x
    rw [dist_comm y x] at h'
    exact abs_le.mpr ⟨by linarith [h'],h1 _ _⟩
  have hu : u x ≤ f x := by simpa using hmin x x
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have h0 : f x - f (z x) ≤ ε + L * dist x (z x) := by
    rcases lt_or_ge (dist x (z x)) δ with h'|h'
    · have hv := hd h'
      rw [Real.dist_eq] at hv
      exact ((le_abs_self _).trans hv.le).trans
        (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))
    have h2 : 2 ≤ L * dist x (z x) :=
      (div_mul_cancel₀ 2 hδ.ne').symm.le.trans (mul_le_mul_of_nonneg_left h' hL)
    linarith [abs_le.mp (hb x),abs_le.mp (hb (z x))]
  change f x - (f (z x) + L * dist x (z x)) ≤ ε
  linarith

theorem invariant_approx {f : G.Space → ℂ} (hf : OnFibres G φ f) (hc : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hε : 0 < ε) :
    ∃ (u : G.Space → ℂ) (K : ℝ≥0), LipschitzWith K u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      OnFibres G φ u ∧ ∀ x, ‖f x - u x‖ ≤ ε := by
  obtain ⟨R,hR,r,hr',hr,he⟩ := h.envelope
    (f := Complex.re ∘ f) (fun x y h => congrArg Complex.re (hf x y h))
    (Complex.continuous_re.comp hc)
    (fun x => (Complex.abs_re_le_norm _).trans (hb x)) (half_pos hε)
  obtain ⟨I,hI,i,hi',hi,hj⟩ := h.envelope
    (f := Complex.im ∘ f) (fun x y h => congrArg Complex.im (hf x y h))
    (Complex.continuous_im.comp hc)
    (fun x => (Complex.abs_im_le_norm _).trans (hb x)) (half_pos hε)
  let u := fun x => (⟨r x,i x⟩ : ℂ)
  refine ⟨fun x => Coord.clip (u x),⟨R+I,add_nonneg hR hI⟩,
    LipschitzWith.of_dist_le_mul ?_,fun _ => Coord.norm_clip _,?_,fun x => ?_⟩
  · intro x y
    rw [dist_eq_norm_sub]
    apply (Coord.clip_contract _ _).trans
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |r x-r y|+|i x-i y| ≤ (R+I)*dist x y
    rw [add_mul]
    exact add_le_add (hr x y) (hi x y)
  · intro x y hxy
    exact congrArg Coord.clip (Complex.ext (hr' x y hxy) (hi' x y hxy))
  have hh := Coord.clip_contract (f x) (u x)
  rw [Coord.clip_eq (hb x)] at hh
  exact hh.trans ((Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (he x) (hj x)).trans_eq (add_halves _)))

theorem covered_approx (hc : Continuous φ) (hq : ∀ i, RatVec (φ (axis i 1)))
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y)
    (he : e ≤ D) (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    {F : G.Space → ℂ} (hF : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hf : OnFibres G φ F) (hε : 0 < ε) :
    ∃ (u : G.Space → ℂ) (K : ℝ≥0), LipschitzWith K u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (Source.mk d G (fun x => u (G.project x))).Cover D ∧ ∀ x, ‖F x - u x‖ ≤ ε := by
  obtain ⟨u,K,hl,hb',hu,he'⟩ := h.invariant_approx hf hF hb hε
  have hd' : G.Decoder 1 K (fun x => u (G.project x)) := by
    refine ⟨fun _ => hb' _,fun x y => ?_⟩
    rw [← dist_eq_norm_sub]
    exact hl.dist_le_mul _ _
  exact ⟨u,K,hl,hb',Source.cover_of_kernel (s := ⟨d,G,fun x => u (G.project x)⟩)
    hd' K.coe_nonneg he hr hp h hc hq hd hu,he'⟩

#print axioms envelope
#print axioms invariant_approx
#print axioms covered_approx
end Filtered
end Cyclic.Sharp.Transfer
