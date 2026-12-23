import SharpGowersRadicalDefs
import SharpDescentFibreEnvelope

/-! The corrected first derivative descends to the extension with no
remaining phase in its two-fold derivative. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
variable {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}
open Gowers (delta)


theorem Gauge.periodic (hg : Gauge M Q v b) (z : Torus t) (n : Z d) :
    Function.Periodic (modulated v b Q z) (lattice M n) := by
  intro x
  rw [modulated,hg.shift,hg.add,Twist.phase_add,Gowers.e_neg,modulated]
  linear_combination Gowers.e (b z x) * delta (v z) Q x *
    unit_right (Twist.phase_norm (b z (lattice M n)))

theorem Gauge.of_support (h : Radial M P Q v)
    (hm : Measurable (Function.uncurry b)) (ha : ∀ z x y, b z (x+y) = b z x + b z y)
    (hs : ∀ z n x, Q x ≠ 0 → P n (x+v z) = P n x + b z (lattice M n)) :
    Gauge M Q v b := by
  refine ⟨hm,ha,?_⟩
  intro z n x
  rw [delta,add_right_comm x (lattice M n), h.transform,h.transform,delta]
  by_cases hx : Q x = 0
  · simp [hx]
  rw [hs _ _ _ hx,Twist.phase_add,map_mul,map_mul,Gowers.e_neg]
  linear_combination conj (Gowers.e (b z (lattice M n))) * Q x * conj (Q (x+v z)) *
    unit_right (Twist.phase_norm (P n x))

theorem Gauge.lift (hg : Gauge M Q v b) (z : Torus t) (x : Cover d m) :
    correctedK M Q v b z (Ext.lift M x) = modulated v b Q z x := by
  obtain ⟨n,he⟩ := same_lift (Ext.lift_sectionRep (Ext.lift M x))
  rw [correctedK,he,hg.periodic _ _ _]

theorem Gauge.second (hg : Gauge M Q v b) (z : Torus t) (a c x : Cover d m) :
    delta a (delta c (modulated v b Q z)) x = delta (v z) (delta a (delta c Q)) x := by
  have he (y : Cover d m) : delta c (modulated v b Q z) y =
      conj (Gowers.e (b z c)) * delta c (delta (v z) Q) y := by
    unfold modulated
    rw [delta_product,linear_phase (hg.add z)]
  rw [delta_swap (v z) a,delta_swap (v z) c]
  conv_lhs => rw [delta, he, he, map_mul]
  conv_rhs => rw [delta]
  linear_combination delta c (delta (v z) Q) x * conj (delta c (delta (v z) Q) (x+a)) *
    unit_right (show ‖conj (Gowers.e (b z c))‖ = 1 by rw [Complex.norm_conj,Twist.phase_norm])

theorem Gauge.delta_at (hg : Gauge M Q v b) (z : Torus t) (a c x : Cover d m) :
    delta (Ext.lift M a) (delta (Ext.lift M c) (correctedK M Q v b z)) (Ext.lift M x) =
    delta (v z) (delta a (delta c Q)) x := by
  rw [← hg.second]
  simp only [delta, ← map_add,hg.lift]

theorem pair_majorant {ι : Type} (A G : ι → ℝ)
    (ha : Summable (fun i => (A i)^2)) (hb : Summable (fun i => (G i)^2))
    (ha1 : (∑' i, (A i)^2) ≤ 1) (hb1 : (∑' i, (G i)^2) ≤ 1) :
    ∃ w : ι → ℝ, Summable w ∧ (∑' i, w i) ≤ 1 ∧ ∀ i, A i * G i ≤ w i := by
  refine ⟨fun i => ((A i)^2 + (G i)^2)/2, (ha.add hb).div_const _,?_,?_⟩
  · rw [tsum_div_const,ha.tsum_add hb]
    linarith
  · intro i
    nlinarith only [sq_nonneg (A i-G i)]

namespace Radial
variable (h : Radial M P Q v)
include h

theorem S_eq (hg : Gauge M Q v b) (z : Torus t) (q : Ext M × Ext M) :
    Fibre.S M (correctedK M Q v b) z q = row M Q v z q := by
  have _ := h.add
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simpa only [Ext.lift_sectionRep] using!
    hg.delta_at z (Ext.sectionRep q.1) (Ext.sectionRep q.2) (Ext.sectionRep x)

theorem corrected_measurable (hg : Gauge M Q v b) :
    Measurable (Function.uncurry (correctedK M Q v b)) := by
  have he : Measurable (fun p : Torus t × Ext M => b p.1 (Ext.sectionRep p.2)) :=
    hg.measurable.comp (measurable_fst.prodMk ((Ext.measurable_sectionRep M).comp measurable_snd))
  have hm := h.meas
  have hv := h.measurable
  have hx : Measurable (fun p : Torus t × Ext M => Ext.sectionRep p.2) :=
    (Ext.measurable_sectionRep M).comp measurable_snd
  exact (measurable_e.comp he).mul ((hm.comp hx).mul
    (continuous_star.measurable.comp (hm.comp (hx.add (hv.comp measurable_fst)))))

theorem corrected_norm (b : Torus t → Cover d m → ℝ) (z : Torus t) (x : Ext M) :
    ‖correctedK M Q v b z x‖ = ‖value M Q x‖ * ‖value M Q (x+Ext.lift M (v z))‖ := by
  rw [correctedK,modulated,norm_mul,Twist.phase_norm,one_mul,delta,norm_mul,
    Complex.norm_conj,h.toData.norm_lift (Ext.sectionRep x + v z), map_add,Ext.lift_sectionRep]
  rfl

theorem fibre_majorant (hQ : FibreBound M Q) (a : Torus d) (z : Torus t) :
    ∃ w : Z m → ℝ, Summable w ∧ (∑' l, w l) ≤ 1 ∧
      ∀ l, ‖correctedK M Q v b z (Ext.mk M a l)‖ ≤ w l := by
  let s := Ext.lift M (v z)
  let k := s.label - M *ᵥ Ext.carry a s.base
  let e := Equiv.addRight k
  have he (l : Z m) : Ext.mk M a l + s = Ext.mk M (a+s.base) (e l) := by
    apply Ext.ext
    · rfl
    · simp only [Ext.add_label,Ext.mk_label,Ext.mk_base,e,Equiv.coe_addRight,k]
      abel
  let G := fun l => ‖value M Q (Ext.mk M (a+s.base) l)‖^2
  have hG : Summable (fun l => G (e l)) := (e.summable_iff (f := G)).mpr (hQ.sum (a+s.base))
  have hG1 : (∑' l, G (e l)) ≤ 1 := (e.tsum_eq G).le.trans (hQ.bound (a+s.base))
  obtain ⟨w,hw,h1,h2⟩ := pair_majorant (fun l => ‖value M Q (Ext.mk M a l)‖)
    (fun l => ‖value M Q (Ext.mk M (a+s.base) (e l))‖)
    (hQ.sum a) hG (hQ.bound a) hG1
  refine ⟨w,hw,h1,fun l => ?_⟩
  rw [h.corrected_norm]
  change ‖value M Q (Ext.mk M a l)‖ * ‖value M Q (Ext.mk M a l+s)‖ ≤ w l
  rw [he]
  exact h2 l

theorem fibreData (hg : Gauge M Q v b) (hQ : FibreBound M Q) :
    Fibre.Data (correctedK M Q v b) := by
  refine ⟨h.corrected_measurable hg,?_,?_⟩
  · intro z a
    obtain ⟨w,hw,_,he⟩ := h.fibre_majorant (b := b) hQ a z
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hw
  · intro z a
    obtain ⟨w,hw,hh,he⟩ := h.fibre_majorant (b := b) hQ a z
    exact ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hw).tsum_le_tsum he hw).trans hh

end Radial
#print axioms Gauge.second
#print axioms Radial.S_eq
#print axioms Radial.fibreData
end Cyclic.Sharp.Lifted
