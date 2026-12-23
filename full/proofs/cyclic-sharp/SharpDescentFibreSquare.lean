import SharpDescentFibrePacket

/-! Resolve the three nonbase vertices with independent frequency
parameters. On integrating in these variables we recover the original
square, with its two adjacent vertices conjugated. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}

abbrev Aux (m : ℕ) := Torus m × Torus m × Torus m
abbrev law (m : ℕ) := (haar m).prod ((haar m).prod (haar m))

def resolved (H : Torus t → Ext M → ℂ) (z : Torus t) (q : Ext M × Ext M) (x : Ext M)
    (u : Aux m) :=
  H z x * (probe (barred H) z (x+q.1) u.1 *
    (probe (barred H) z (x+q.2) u.2.1 * probe H z (x+(q.1+q.2)) u.2.2))

namespace Data
variable (h : Data H)
include h

lemma resolved_meas (z : Torus t) (q : Ext M × Ext M) (x : Ext M) :
    Measurable (resolved H z q x) :=
  measurable_const.mul (((h.barred.probe_meas z (x+q.1)).comp measurable_fst).mul
    (((h.barred.probe_meas z (x+q.2)).comp measurable_snd.fst).mul
      ((h.probe_meas z (x+(q.1+q.2))).comp measurable_snd.snd)))

lemma resolved_bound (z : Torus t) (q : Ext M × Ext M) (x : Ext M) (u : Aux m) :
    ‖resolved H z q x u‖ ≤ ‖H z x‖ := by
  simp only [resolved,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀
    (h.barred.probe_bound _ _ _) (by positivity)
    (mul_le_one₀ (h.barred.probe_bound _ _ _) (norm_nonneg _) (h.probe_bound _ _ _)))

theorem resolve (z : Torus t) (q : Ext M × Ext M) (x : Ext M) :
    (∫ u, resolved H z q x u ∂law m) = Gowers.delta q.1 (Gowers.delta q.2 (H z)) x := by
  unfold resolved law
  rw [integral_const_mul,integral_prod_mul (probe (Fibre.barred H) z (x+q.1)) (fun p : Torus m × Torus m => probe (Fibre.barred H) z (x+q.2) p.1 *
    probe H z (x+(q.1+q.2)) p.2),integral_prod_mul (probe (Fibre.barred H) z (x+q.2)) (probe H z (x+(q.1+q.2))),h.barred.inversion,
    h.barred.inversion,h.inversion]
  simp only [Fibre.barred,Gowers.delta,map_mul,Complex.conj_conj,add_assoc]
  ring

theorem resolve_fibre (z : Torus t) (q : Ext M × Ext M) (a : Torus d) :
    (∑' l, Gowers.delta q.1 (Gowers.delta q.2 (H z)) (Ext.mk M a l)) =
      ∫ u, ∑' l, resolved H z q (Ext.mk M a l) u ∂law m := by
  let F := fun l => resolved H z q (Ext.mk M a l)
  have hi (l : Z m) : Integrable (F l) (law m) :=
    Integrable.of_bound (h.resolved_meas _ _ _).aestronglyMeasurable _
      (Filter.Eventually.of_forall (h.resolved_bound z q (Ext.mk M a l)))
  have hs : Summable (fun l => ∫ u, ‖F l u‖ ∂law m) := by
    apply (h.sum z a).of_norm_bounded
    intro l
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply (integral_mono (hi l).norm (integrable_const ‖H z (Ext.mk M a l)‖)
      (h.resolved_bound z q (Ext.mk M a l))).trans
    simp [Measure.real_def]
  exact (tsum_congr (fun l => (h.resolve z q (Ext.mk M a l)).symm)).trans
    (integral_tsum_of_summable_integral_norm hi hs)

end Data

#print axioms Data.resolve
#print axioms Data.resolve_fibre

end Cyclic.Sharp.Fibre
