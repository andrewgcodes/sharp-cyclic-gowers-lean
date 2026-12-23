import SharpDescentFibreApply
import SharpPartnersE2Defs

/-! The restricted real lift and the canonical lift of a restricted
torus point differ by a lattice vector. Periodicity of the second
derivatives identifies their square averages, including at the cut. -/
noncomputable section
namespace Cyclic.Sharp.Lifted.E2
open MeasureTheory Coord Vertical Gowers
open scoped Matrix
set_option autoImplicit false

variable {d m t s : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
    {b : Torus s → Cover d m → ℝ}

theorem v_comp (m : ℕ) (i : Primitive d t) (j : Primitive t s) (z : Torus s) :
    v (m := m) (i.comp j) z = v i (j.torus z) +
      (i.re (realZ (Ext.floorTuple (j.re (Ext.rep z)))),0) := by
  have h := congrArg i.re (Split.split_rep (j.re (Ext.rep z)))
  change i.re (Ext.rep (j.torus z) + realZ (Ext.floorTuple (j.re (Ext.rep z)))) =
    i.re (j.re (Ext.rep z)) at h
  rw [map_add] at h
  exact Prod.ext h.symm (zero_add _).symm

theorem row_comp (i : Primitive d t) (j : Primitive t s)
    (hper : ∀ n a c, Function.Periodic (delta a (delta c Q)) (i.re (realZ n),0))
    (z : Torus s) (q : Ext M × Ext M) :
    row M Q (v i) (j.torus z) q = row M Q (v (i.comp j)) z q := by
  unfold row sectionMean
  apply integral_congr_ae
  filter_upwards with x
  let f := delta (Ext.sectionRep q.1) (delta (Ext.sectionRep q.2) Q)
  change f _ * _ = f _ * _
  have he : f (Ext.sectionRep x + v (i.comp j) z) = f (Ext.sectionRep x + v i (j.torus z)) := by
    rw [v_comp,← add_assoc]
    exact hper _ _ _ _
  exact congrArg (fun t => f (Ext.sectionRep x) * star t) he.symm

theorem moment_comp (i : Primitive d t) (j : Primitive t s)
    (hper : ∀ n a c, Function.Periodic (delta a (delta c Q)) (i.re (realZ n),0))
    (h : Radial M P Q (v (i.comp j))) (hg : Gauge M Q (v (i.comp j)) b)
    (hQ : FibreBound M Q) :
    (∫ q, (∫ z, row M Q (v i) (j.torus z) q ∂haar s).re ∂(Ext.μ M).prod (Ext.μ M)) =
    ∫ z, ∫ ξ, ‖Ext.hat (correctedK M Q (v (i.comp j)) b z) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s := by
  simp_rw [row_comp i j hper]
  exact h.moment_corrected hg hQ (AddMonoidHom.id (Torus s)) measurable_id

#print axioms row_comp
#print axioms moment_comp

end Cyclic.Sharp.Lifted.E2
