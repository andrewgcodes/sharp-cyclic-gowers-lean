import SharpDenomLastIntegral
import SharpDenomLastAtoms

/-! The additive coupling obtained by integrating the four-point density. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

open Euclid

def atomWeight (m : Measure E) (p : E → Z r → ℝ) (i : Z r) : ℝ≥0∞ :=
  ∫⁻ x, val p i x ∂m

def quadWeight (m : Measure E) (p : E → Z r → ℝ) (u : Three (Z r)) : ℝ≥0∞ :=
  ∫⁻ z, cell p u.1 u.2.1 u.2.2 z ∂(m.prod m).prod m

def marginal (m : Measure E) (p : E → Z r → ℝ) : Measure (Z r) :=
  atoms (atomWeight m p) id

def joint (m : Measure E) (p : E → Z r → ℝ) : Measure (Four (Z r)) :=
  atoms (quadWeight m p) complete

namespace Weights
variable {m : Measure E} {p : E → Z r → ℝ} (h : Weights m p)
include h

section
omit [AddCommGroup E]

theorem marginal_total : marginal m p Set.univ ≤ 1 := by
  rw [marginal,atoms_total]
  unfold atomWeight
  rw [← lintegral_tsum (fun i => (h.val_meas i).aemeasurable)]
  exact h.full_int

theorem marginal_atom (i : Z r) : (marginal m p).real {i} = ∫ x, p x i ∂m := by
  rw [measureReal_def,marginal,atoms_singleton,atomWeight]
  unfold val
  rw [← ofReal_integral_eq_lintegral_ofReal (h.weight_integrable i)
      (Filter.Eventually.of_forall fun x => h.nonneg x i),
    ENNReal.toReal_ofReal (integral_nonneg fun x => h.nonneg x i)]

end

variable [MeasurableAdd₂ E] [SigmaFinite m] [m.IsAddLeftInvariant]

theorem joint_mass : joint m p Set.univ = ENNReal.ofReal (energy m p) := by
  rw [joint,atoms_total,h.energy_cells]
  unfold quadWeight
  rw [ENNReal.tsum_prod (f := fun i (t : Z r × Z r) =>
        ∫⁻ z, cell p i t.1 t.2 z ∂(m.prod m).prod m)]
  exact tsum_congr fun i => ENNReal.tsum_prod (f := fun j l =>
    ∫⁻ z, cell p i j l z ∂(m.prod m).prod m)

theorem quad4 (i j l : Z r) :
    quadWeight m p (i,j,l) ≤ atomWeight m p i * atomWeight m p j * atomWeight m p l := by
  apply le_trans _ (triple4 m (h.val_meas i) (h.val_meas j) (h.val_meas l)).le
  exact lintegral_mono fun z => mul_le_of_le_one_right' (h.val_bound (j+l-i) _)

theorem quad3 (i j l : Z r) :
    quadWeight m p (i,j,l) ≤ atomWeight m p i * atomWeight m p j * atomWeight m p (j+l-i) := by
  apply le_trans _ (triple3 m (h.val_meas i) (h.val_meas j) (h.val_meas (j+l-i))).le
  exact lintegral_mono fun z => mul_le_mul_left (mul_le_of_le_one_right'
    (h.val_bound l _)) _

theorem quad2 (i j l : Z r) :
    quadWeight m p (i,j,l) ≤ atomWeight m p i * atomWeight m p l * atomWeight m p (j+l-i) := by
  apply le_trans _ (triple2 m (h.val_meas i) (h.val_meas l) (h.val_meas (j+l-i))).le
  exact lintegral_mono fun z => mul_le_mul_left (mul_le_mul_left
    (mul_le_of_le_one_right' (h.val_bound j _)) _) _

variable [MeasurableNeg E] [m.IsNegInvariant]

theorem quad1 (i j l : Z r) :
    quadWeight m p (i,j,l) ≤ atomWeight m p j * atomWeight m p l * atomWeight m p (j+l-i) := by
  apply le_trans _ (triple1 m (h.val_meas j) (h.val_meas l) (h.val_meas (j+l-i))).le
  exact lintegral_mono fun z => mul_le_mul_left (mul_le_mul_left
    (mul_le_of_le_one_left' (h.val_bound i _)) _) _

theorem coupling {n : ℕ} (he : eps n ≤ energy m p) :
    Euclid.Coupling (marginal m p) (joint m p) n := by
  have _ : IsFiniteMeasure (atoms (atomWeight m p) id) :=
    ⟨h.marginal_total.trans_lt ENNReal.one_lt_top⟩
  refine ⟨h.marginal_total,(ENNReal.ofReal_le_ofReal he).trans_eq h.joint_mass.symm,
    atoms_ae _ complete _ complete_rel,?_,?_,?_,?_⟩
  · apply atoms_map_le _ _ _ _ bij1
    rintro ⟨i,j,l⟩
    rw [marginal,atoms_triple]
    exact h.quad1 i j l
  · apply atoms_map_le _ _ _ _ bij2
    rintro ⟨i,j,l⟩
    rw [marginal,atoms_triple]
    exact h.quad2 i j l
  · apply atoms_map_le _ _ _ _ bij3
    rintro ⟨i,j,l⟩
    rw [marginal,atoms_triple]
    exact h.quad3 i j l
  · apply atoms_map_le _ _ _ _ bij4
    rintro ⟨i,j,l⟩
    rw [marginal,atoms_triple]
    exact h.quad4 i j l

#print axioms coupling
#print axioms marginal_atom
end Weights
end Cyclic.Sharp.Last
end
