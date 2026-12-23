import SharpControlBand

/-! Orthogonal projection identity on a finite active band. The two
automorphy multipliers cancel before integrating over the extension.
This gives the exact pairing, with no estimate involving the band size. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory Finset Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}
  (S : Finset (MidFreq G))

lemma projected_times (p : Packet G f χ U N) (i : Primitive (count G 1) s) (x : Cover G) :
    p.projected i x * conj (p.trunc i S x) = ↑(‖p.trunc i S x‖^2) := by
  unfold trunc
  split
  · rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp

lemma band_sq (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => ‖p.val i S x‖^2) (Ext.μ (M G χ)) := by
  apply (p.val_int i S hf).norm.mono'
    ((p.val_meas i S).norm.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (p.trunc_bound i S hf _)

lemma band_pair_int (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => gauged G f χ U (Ext.sectionRep x) * conj (p.val i S x))
      (Ext.μ (M G χ)) := by
  have hm := (gauged_measurable G χ U f.continuous).comp (Ext.measurable_sectionRep (M G χ))
  refine (p.val_int i S hf).norm.mono'
    (hm.mul (Complex.continuous_conj.measurable.comp (p.val_meas i S))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Complex.norm_conj,gauged_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (mode_bound G hf _ _ _)

namespace Flat
variable (h : p.Flat i)
include h

lemma trunc_fixed (x : Cover G) {z : Horiz G} (hz : z ∈ realSpace i.K) :
    p.trunc i S (x+(z,0)) = p.trunc i S x := by
  rw [trunc,trunc,active_passive U x (h.radical.passive hz),h.proj_fixed x hz]

lemma trunc_shift (x : Cover G) (n : Period G) :
    p.trunc i S (x + shiftVector G χ n) =
      Gowers.e (gaugePhase G χ U n x) * p.trunc i S x := by
  rw [trunc,trunc,active_shift,h.proj_shift]
  split <;> simp

lemma trunc_zero {x : Cover G} (hx : x ∉ p.kept) : p.trunc i S x = 0 := by
  rw [trunc,h.proj_support _ hx]
  split <;> rfl

lemma cancel (x : Cover G) :
    p.signal (Ext.sectionRep (Ext.lift (M G χ) x)) *
      conj (p.trunc i S (Ext.sectionRep (Ext.lift (M G χ) x))) =
      p.signal x * conj (p.trunc i S x) := by
  let v := Ext.sectionRep (Ext.lift (M G χ) x)
  let n := Ext.floorTuple x.1
  have he : v + shiftVector G χ n = x := restore G χ x
  conv_rhs => rw [← he]
  rw [p.signal_shift,h.trunc_shift,map_mul,mul_mul_mul_comm,
    Complex.mul_conj',Twist.phase_norm,Complex.ofReal_one,one_pow,one_mul]

lemma translated_pair (t : Torus s) :
    (∫ x, p.signal (Ext.sectionRep x + slide G i t) * conj (p.val i S x) ∂Ext.μ (M G χ)) =
    ∫ x, p.signal (Ext.sectionRep x) * conj (p.val i S x) ∂Ext.μ (M G χ) := by
  rw [← integral_add_left_eq_self (μ := Ext.μ (M G χ))
    (fun x => p.signal (Ext.sectionRep x) * conj (p.val i S x))
    (Ext.lift (M G χ) (slide G i t))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have he : Ext.lift (M G χ) (slide G i t) + x =
      Ext.lift (M G χ) (Ext.sectionRep x + slide G i t) := by
    rw [map_add,Ext.lift_sectionRep,add_comm]
  rw [he,val,val,h.cancel S]
  have hs : p.trunc i S (Ext.sectionRep x + slide G i t) = p.trunc i S (Ext.sectionRep x) :=
    h.trunc_fixed S _ (flat_mem i _)
  rw [hs]

theorem pairing_energy (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, gauged G f χ U (Ext.sectionRep x) * conj (p.val i S x) ∂Ext.μ (M G χ)) =
    (p.bandEnergy i S : ℂ) := by
  let J := fun (t : Torus s) (x : Extension G χ) =>
    p.signal (Ext.sectionRep x + slide G i t) * conj (p.val i S x)
  have hm : Measurable (Function.uncurry J) :=
    (p.signal_meas.comp (((Ext.measurable_sectionRep (M G χ)).comp measurable_snd).add
      ((slide_meas i).comp measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp ((p.val_meas i S).comp measurable_snd))
  have hi : Integrable (Function.uncurry J) ((haar s).prod (Ext.μ (M G χ))) := by
    refine ((integrable_const (μ := haar s) (1:ℝ)).mul_prod (p.val_int i S hf).norm).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry,J]
    rw [norm_mul,Complex.norm_conj,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.signal_bound hf _)
  calc
    _ = ∫ x, p.signal (Ext.sectionRep x) * conj (p.val i S x) ∂Ext.μ (M G χ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : Ext.sectionRep x ∈ p.kept
      · simp only [signal,Set.indicator_of_mem hx]
      simp only [val,h.trunc_zero S hx,map_zero,mul_zero]
    _ = ∫ t, ∫ x, J t x ∂Ext.μ (M G χ) ∂haar s := by
      simp only [J,h.translated_pair S,integral_const,probReal_univ,one_smul]
    _ = ∫ x, ∫ t, J t x ∂haar s ∂Ext.μ (M G χ) := integral_integral_swap hi
    _ = _ := by
      rw [bandEnergy,← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [J,integral_mul_const]
      exact projected_times S p i _

#print axioms translated_pair
#print axioms pairing_energy
end Flat
end Cyclic.Sharp.Vertical.Packet
