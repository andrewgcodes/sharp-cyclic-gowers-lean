import SharpControlInverse
import SharpControlCell
import CoordResolutionLocal

/-!
# Lifting small displacements through an embedding

Over a bounded set of representatives, the lattice element comparing
two points varies discretely. Near a zero displacement it is the image
of a fixed source element. Compactness makes the radius uniform.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

abbrev Triple (d e : ℕ) := Vec d × Vec d × Vec e

def latticeStep (J : Model e) (φ : Vec d → Vec e) (p : Triple d e) :=
  J.motion (φ p.1) (φ p.2.1) p.2.2

def liftStep (G : Model d) (z : Vec d) (p : Triple d e) :=
  G.mul (G.mul p.2.1 z) (G.inv p.1)

def chart (G : Model d) (J : Model e) (φ : Vec d → Vec e) (r : ℝ) : Set (Triple d e) :=
  {p | ∃ z, integral (φ z) ∧ ‖latticeStep J φ p - φ z‖ < 1 ∧ ‖liftStep G z p‖ < r}

lemma continuous_latticeStep (J : Model e) (hc : Continuous φ) :
    Continuous (latticeStep J φ) := by
  exact J.continuous_mul.comp ((J.continuous_inv.comp (hc.comp continuous_snd.fst)).prodMk
    (J.continuous_mul.comp ((continuous_snd.snd).prodMk (hc.comp continuous_fst))))

lemma continuous_liftStep (G : Model d) (z : Vec d) :
    Continuous (liftStep (e := e) G z) :=
  G.continuous_mul.comp ((G.continuous_mul.comp
    (continuous_snd.fst.prodMk continuous_const)).prodMk (G.continuous_inv.comp continuous_fst))

lemma chart_open (G : Model d) (J : Model e) (hc : Continuous φ) (r : ℝ) :
    IsOpen (chart G J φ r) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨z,hz,he,hr⟩
  let S := {q | ‖latticeStep J φ q - φ z‖ < 1} ∩
    {q | ‖liftStep G z q‖ < r}
  refine ⟨S,fun q hq => ⟨z,hz,hq.1,hq.2⟩,?_,he,hr⟩
  exact (isOpen_lt ((continuous_latticeStep J hc).sub continuous_const).norm continuous_const).inter
    (isOpen_lt (continuous_liftStep G z).norm continuous_const)

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma at_zero {p : Triple d e} (hp : integral (latticeStep J φ p)) (hz : p.2.2 = 0)
    {r : ℝ} (hr : 0 < r) : p ∈ chart G J φ r := by
  let z := G.mul (G.inv p.2.1) p.1
  have he : latticeStep J φ p = φ z := by
    rw [latticeStep,Model.motion,hz,J.zero_mul]
    exact (by rw [show z = _ from rfl,h.mul,h.inv])
  refine ⟨z,he ▸ hp,by rw [he,sub_self,norm_zero];exact zero_lt_one,?_⟩
  simpa only [liftStep,z,Model.mul_inv_cancel,Model.mul_inv,norm_zero] using hr

lemma uniform_chart (hc : Continuous φ) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : Vec d) (b : Vec e),
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖b‖ < δ →
      integral (J.motion (φ x) (φ y) b) → (x,y,b) ∈ chart G J φ r := by
  let K := Metric.closedBall (0 : Vec d) R
  let S := K ×ˢ (K ×ˢ Metric.closedBall (0 : Vec e) 1)
  let Bad := S ∩ {p | integral (latticeStep J φ p)} ∩ (chart G J φ r)ᶜ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := hK.prod (hK.prod (isCompact_closedBall _ _))
  have hB : IsCompact Bad :=
    (hS.inter_right (isClosed_integral.preimage (continuous_latticeStep J hc))).inter_right
      (chart_open G J hc r).isClosed_compl
  have hp (p : Triple d e) (hm : p ∈ Bad) : 0 < ‖p.2.2‖ := by
    exact norm_pos_iff.mpr (fun e => hm.2 (h.at_zero hm.1.2 e hr))
  obtain ⟨δ,hδ,hmin⟩ := positive_minimum hB continuous_snd.snd.norm hp
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,fun x y b hx hy hb hi => ?_⟩
  obtain ⟨hb',hb''⟩ := lt_min_iff.mp hb
  by_contra hbad
  have hs : (x,y,b) ∈ S := by
    exact ⟨by simpa [K,Metric.mem_closedBall] using hx,
      by simpa [K,Metric.mem_closedBall] using hy,by simpa [Metric.mem_closedBall] using hb'.le⟩
  exact hb''.not_ge (hmin (x,y,b) ⟨⟨hs,hi⟩,hbad⟩)

lemma lift_small (hc : Continuous φ) (hd : ∀ x, integral (φ x) → integral x)
    (hs : ScaledAxes φ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : Vec d) (b : Vec e), ‖b‖ < δ →
      J.EquivMod (J.mul b (φ x)) (φ y) →
      ∃ a, ‖a‖ ≤ r ∧ φ a = b ∧ G.EquivMod (G.mul a x) y := by
  obtain ⟨R,_,hR⟩ := h.cell hs
  obtain ⟨δ,hδ,hδ'⟩ := h.uniform_chart hc R hr
  refine ⟨δ,hδ,fun x y b hb he => ?_⟩
  obtain ⟨u,hu,heu⟩ := hR x
  obtain ⟨v,hv,hev⟩ := hR y
  have hi := Model.motion_integral (Model.equiv_change heu hev he)
  obtain ⟨z,hz,hz',ha⟩ := hδ' u v b hu hv hb hi
  have heq := sub_eq_zero.mp (integral_small (hi.sub hz) hz')
  let a := G.mul (G.mul v z) (G.inv u)
  have he' : φ a = b := by
    unfold a
    rw [h.mul,h.mul,h.inv,← heq,J.motion_cancel]
  refine ⟨a,ha.le,he',h.equiv_reflect hd ?_⟩
  rw [h.mul,he']
  exact he

#print axioms uniform_chart
#print axioms lift_small
end Filtered
end Cyclic.Sharp.Transfer
