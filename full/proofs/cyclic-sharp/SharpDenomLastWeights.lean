import SharpDenomLastDefs

/-! Pointwise control of the infinite energy sum. Nonnegative extended
reals let us rearrange sums before proving integrability on the base. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

def val (p : E → Z r → ℝ) (i : Z r) (x : E) : ℝ≥0∞ := ENNReal.ofReal (p x i)

def full (p : E → Z r → ℝ) (x : E) : ℝ≥0∞ := ∑' i, val p i x

def cell (p : E → Z r → ℝ) (i j l : Z r) (z : (E × E) × E) : ℝ≥0∞ :=
  val p i z.2 * val p j (z.2+z.1.1) * val p l (z.2+z.1.2) *
    val p (j+l-i) (z.2+z.1.1+z.1.2)

def allCells (p : E → Z r → ℝ) (z : (E × E) × E) : ℝ≥0∞ :=
  ∑' i, ∑' j, ∑' l, cell p i j l z

private theorem transfer_sum {ι : Type} {f : ι → ℝ} {g : ι → ℝ≥0∞}
    (hg : (∑' i, g i) ≠ ∞) (hf : ∀ i, 0 ≤ f i) (he : ∀ i, ENNReal.ofReal (f i) = g i) :
    ENNReal.ofReal (∑' i, f i) = ∑' i, g i := by
  have hs : Summable f := (ENNReal.summable_toReal hg).congr fun i => by
    rw [← he, ENNReal.toReal_ofReal (hf i)]
  rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact tsum_congr he

namespace Weights
variable {m : Measure E} {p : E → Z r → ℝ} (h : Weights m p)
include h

section
omit [AddCommGroup E]

theorem val_meas (i : Z r) : Measurable (val p i) := (h.meas i).ennreal_ofReal

theorem full_meas : Measurable (full p) := Measurable.tsum h.val_meas

theorem full_eq (x : E) : full p x = ENNReal.ofReal (∑' i, p x i) :=
  (ENNReal.ofReal_tsum_of_nonneg (h.nonneg x) (h.summable x)).symm

theorem full_bound (x : E) : full p x ≤ 1 :=
  (h.full_eq x).le.trans ((ENNReal.ofReal_le_ofReal (h.bound x)).trans_eq ENNReal.ofReal_one)

theorem val_bound (i : Z r) (x : E) : val p i x ≤ 1 :=
  (ENNReal.le_tsum (f := fun j => val p j x) i).trans (h.full_bound x)

theorem full_int : (∫⁻ x, full p x ∂m) ≤ 1 := by
  simp only [h.full_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable
    (Filter.Eventually.of_forall fun x => tsum_nonneg (h.nonneg x))]
  exact (ENNReal.ofReal_le_ofReal h.total).trans_eq ENNReal.ofReal_one

theorem weight_integrable (i : Z r) : Integrable (fun x => p x i) m :=
  h.integrable.mono_nonneg (h.meas i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h.nonneg x i)
    (Filter.Eventually.of_forall fun x => (h.summable x).le_tsum i (fun j _ => h.nonneg x j))

end

theorem allCells_bound (z : (E × E) × E) :
    allCells p z ≤ full p z.2 * full p (z.2+z.1.1) * full p (z.2+z.1.2) := by
  unfold allCells
  apply le_trans (b := ∑' i, ∑' j, ∑' l,
    val p i z.2 * val p j (z.2+z.1.1) * val p l (z.2+z.1.2))
  · exact ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j =>
      ENNReal.tsum_le_tsum fun l => mul_le_of_le_one_right' (h.val_bound (j+l-i) _)
  · simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, full, le_refl]

theorem allCells_le (z : (E × E) × E) : allCells p z ≤ full p z.2 :=
  (h.allCells_bound z).trans ((mul_le_of_le_one_right' (h.full_bound _)).trans
    (mul_le_of_le_one_right' (h.full_bound _)))

theorem density_nonneg (q : E × E) (x : E) : 0 ≤ density p q x :=
  tsum_nonneg fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (h.nonneg _ _))
      (h.nonneg _ _)

theorem ofReal_density (z : (E × E) × E) :
    ENNReal.ofReal (density p z.1 z.2) = allCells p z := by
  have ht := ne_of_lt (((h.allCells_le z).trans (h.full_bound _)).trans_lt ENNReal.one_lt_top)
  have hn (i j l : Z r) : 0 ≤
      p z.2 i * p (z.2+z.1.1) j * p (z.2+z.1.2) l * p (z.2+z.1.1+z.1.2) (j+l-i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (h.nonneg _ _))
      (h.nonneg _ _)
  unfold allCells at ht ⊢
  unfold density
  refine transfer_sum ht (fun i => tsum_nonneg fun j => tsum_nonneg (hn i j)) fun i => ?_
  have hi := ENNReal.ne_top_of_tsum_ne_top ht i
  refine transfer_sum hi (fun j => tsum_nonneg (hn i j)) fun j => ?_
  refine transfer_sum (ENNReal.ne_top_of_tsum_ne_top hi j) (hn i j) fun l => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (h.nonneg _ _)),
    ENNReal.ofReal_mul (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)),
    ENNReal.ofReal_mul (h.nonneg _ _)]
  rfl

variable [MeasurableAdd₂ E]

theorem cell_meas (i j l : Z r) : Measurable (cell p i j l) :=
  (((h.val_meas i).comp measurable_snd |>.mul
    ((h.val_meas j).comp (measurable_snd.add measurable_fst.fst))).mul
    ((h.val_meas l).comp (measurable_snd.add measurable_fst.snd))).mul
    ((h.val_meas (j+l-i)).comp ((measurable_snd.add measurable_fst.fst).add measurable_fst.snd))

theorem allCells_meas : Measurable (allCells p) :=
  Measurable.tsum fun i => Measurable.tsum fun j =>
    Measurable.tsum (h.cell_meas i j)

theorem density_meas : Measurable (Function.uncurry (density p)) := by
  have he : Function.uncurry (density p) = fun z => (allCells p z).toReal := by
    funext z
    rw [← h.ofReal_density, ENNReal.toReal_ofReal (h.density_nonneg _ _)]
    rfl
  rw [he]
  exact h.allCells_meas.ennreal_toReal

#print axioms ofReal_density
#print axioms density_meas
end Weights
end Cyclic.Sharp.Last
end
