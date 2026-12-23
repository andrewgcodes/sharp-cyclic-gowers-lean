import SharpControlRational
import SharpControlProjectionApprox

/-!
# Readouts for maps with a kernel

Rational unit images give a compact cell surjecting onto the image in
the target quotient. Equality of the two lattice images in the real
image of the map, in the direction stated below, allows the readout to
descend to this compact set. No injectivity of the real map is required.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
open scoped NNReal
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma constant_on_cosets
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y)
    {F : Vec d → ℂ} (hi : G.Invariant F)
    (hf : ∀ x y, φ x = φ y → F x = F y) {x y : Vec d}
    (he : J.EquivMod (φ x) (φ y)) : F x = F y := by
  have hx : integral (φ (G.mul (G.inv x) y)) := by rw [h.mul,h.inv]; exact he
  obtain ⟨b,hb,heq⟩ := hd _ hx
  have hv : φ (G.mul x b) = φ y := by rw [h.mul,← heq,← h.mul,G.mul_inv_cancel]
  exact (hi x b hb).symm.trans (hf _ _ hv)

lemma image_compact (hc : Continuous φ) (hs : ScaledAxes φ) :
    IsCompact (Set.range (J.project ∘ φ)) ∧
      Topology.IsQuotientMap (Set.rangeFactorization (J.project ∘ φ)) := by
  obtain ⟨R,_,hr⟩ := h.cell hs
  let K := Metric.closedBall (0 : Vec d) R
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p := J.project ∘ φ
  let q := Set.rangeFactorization p
  let u := q ∘ (Subtype.val : K → Vec d)
  have hq : Continuous q := (J.project_continuous.comp hc).rangeFactorization
  have hu : Continuous u := hq.comp continuous_subtype_val
  have hsurj : Function.Surjective u := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy,he⟩ := hr x
    exact ⟨⟨y,by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hy⟩,
      Subtype.ext (J.project_eq.mpr he).symm⟩
  have hK : CompactSpace (Set.range p) := by
    have he := isCompact_range hu
    rw [hsurj.range_eq] at he
    exact ⟨he⟩
  refine ⟨isCompact_iff_compactSpace.mpr hK,?_⟩
  exact (hu.isClosedMap.isQuotientMap hu hsurj).of_comp continuous_subtype_val hq

theorem approximate (hc : Continuous φ) (hq : ∀ i, RatVec (φ (axis i 1)))
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y)
    {F : G.Space → ℂ} (hF : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hf : ∀ x y, φ x = φ y → F (G.project x) = F (G.project y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ W, J.Decoder 1 L W ∧ ∀ x, ‖F (G.project x) - W (φ x)‖ ≤ ε := by
  let p := J.project ∘ φ
  let q := Set.rangeFactorization p
  obtain ⟨hK,hq'⟩ := h.image_compact hc (h.scaledAxes hq)
  let _ : CompactSpace (Set.range p) := isCompact_iff_compactSpace.mp hK
  have hsurj : Function.Surjective q := Set.rangeFactorization_surjective
  let f := fun y => F (G.project (Function.surjInv hsurj y))
  have hi : G.Invariant (fun x => F (G.project x)) :=
    fun x b h' => congrArg F (G.project_eq.mpr (G.equiv_mul h' x)).symm
  have he (x : Vec d) : f (q x) = F (G.project x) :=
    h.constant_on_cosets hd hi hf
      (J.project_eq.mp (congrArg Subtype.val (Function.surjInv_eq hsurj (q x))))
  have hfc : Continuous f := by
    apply hq'.continuous_iff.mpr
    rw [show f ∘ q = F ∘ G.project from funext he]
    exact hF.comp G.project_continuous
  obtain ⟨g,L,hl,hb',hg⟩ := continuous_approx hfc (fun y => hb _) hε
  have hdist (x y : Vec d) : ‖g (q x)-g (q y)‖ ≤ (L:ℝ) * J.dist (φ x) (φ y) := by
    rw [← dist_eq_norm_sub]
    exact hl.dist_le_mul (q x) (q y)
  obtain ⟨W,hW,hw⟩ := J.extend_decoder φ (fun x => g (q x)) L.coe_nonneg
    (fun x => hb' _) hdist
  exact ⟨_,by positivity,W,hW,fun x => by rw [hw,← he x];exact hg _⟩

#print axioms constant_on_cosets
#print axioms image_compact
#print axioms approximate
end Filtered
end Cyclic.Sharp.Transfer
