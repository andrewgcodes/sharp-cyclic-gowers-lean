import SharpControlMoment

/-! The unbounded finite Fourier sum has exact correlation equal to
its squared L² norm. This identity permits a fixed clipping threshold. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet.Flat
open Coord MeasureTheory UnitAddTorus Finset Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}
  (h : p.Flat i) (S : Finset (MidFreq G))

lemma write_integrable (hf : ∀ x, ‖f x‖ ≤ 1) : Integrable (h.write S) G.haar :=
  Integrable.of_bound (h.write_meas S).aestronglyMeasurable S.card
    (Eventually.of_forall (h.write_norm S hf))

lemma square_integrable (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => ‖h.write S x‖^2) G.haar := by
  refine Integrable.of_bound ((h.write_meas S).norm.pow_const 2).aestronglyMeasurable
    ((S.card:ℝ)^2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.write_norm S hf _) _

lemma pairing_integrable (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => f x * conj (h.write S x)) G.haar := by
  apply (h.write_integrable S hf).norm.mono'
    (f.continuous.measurable.mul (Complex.continuous_conj.measurable.comp
      (h.write_meas S))).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)

theorem haar_square (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, ‖h.write S x‖^2 ∂G.haar) = p.bandEnergy i S := by
  rw [integral_haar G _ (h.square_integrable S hf),bandEnergy,
    Ext.integral_sum _ (p.band_sq S i hf)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [h.second_moment S]
  symm
  apply tsum_eq_sum
  intro l hl
  change ‖p.trunc i S (Ext.rep a,l)‖^2 = 0
  rw [p.trunc_off i S _ hl,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem haar_pairing (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, f x * conj (h.write S x) ∂G.haar) = (p.bandEnergy i S : ℂ) := by
  rw [integral_haar G _ (h.pairing_integrable S hf),← h.pairing_energy S hf,
    Ext.integral_sum _ (p.band_pair_int S i hf)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [h.first_moment S]
  symm
  apply tsum_eq_sum
  intro l hl
  change gauged G f χ U (Ext.rep a,l) * conj (p.trunc i S (Ext.rep a,l)) = 0
  rw [p.trunc_off i S _ hl,map_zero,mul_zero]

#print axioms haar_square
#print axioms haar_pairing
end Cyclic.Sharp.Vertical.Packet.Flat
