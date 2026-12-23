import SharpPartnersBridgeSignal
import SharpGowersSectionDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {d m : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
  {B : Set (Ext M)} {T : Param (Ext M) → ℂ} {δ : ℝ}


def raw4 (Q : Cover d m → ℂ) (z : Param (Ext M)) : ℂ :=
  Gowers.cube (Reflect.same Q) (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1)

lemma swap_delta {G : Type} [AddCommGroup G] (a b : G) (f : G → ℂ) :
    Gowers.delta a (Gowers.delta b f) = Gowers.delta b (Gowers.delta a f) := by
  funext x
  simp only [Gowers.delta,map_mul,Complex.conj_conj,add_right_comm x a b]
  ring

lemma fourth (Q : Cover d m → ℂ) (x h k z a : Ext M) :
    raw4 Q (x,h,k,z,a) = Gowers.delta (Ext.sectionRep a) (Gowers.delta (Ext.sectionRep z)
      (Gowers.delta (Ext.sectionRep h) (Gowers.delta (Ext.sectionRep k) Q))) (Ext.sectionRep x) := by
  have he : (fun i => Ext.sectionRep (Reflect.dirs (x,h,k,z,a) i)) =
      Fin.cons (Ext.sectionRep h) (Fin.cons (Ext.sectionRep k) (Fin.cons (Ext.sectionRep z)
        (Fin.cons (Ext.sectionRep a) (fun _ : Fin 0 => (0:Cover d m))))) := by
    funext i
    fin_cases i <;> rfl
  unfold raw4 Reflect.same
  rw [he,← Gowers.cube_delta,← Gowers.cube_delta,← Gowers.cube_delta,← Gowers.cube_delta,
    Gowers.cube_zero,swap_delta (Ext.sectionRep k) (Ext.sectionRep h)]

theorem Data.raw4_bound (h : Data M P Q) (z : Param (Ext M)) :
    ‖raw4 Q z‖ ≤ Star.bound (Star.power (value M Q)) z := by
  have hs : ∀ x, 0 ≤ Star.power (value M Q) x :=
    fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Star.bound_formula hs,raw4,Gowers.cube,norm_prod]
  apply le_of_eq
  apply Fintype.prod_equiv Reflect.toStar
  intro v
  rw [Gowers.norm_twist,Reflect.same,h.norm_lift,Star.power,
    ← Real.rpow_mul (norm_nonneg _),show (16/5:ℝ)*(5/16) = 1 by norm_num,Real.rpow_one,
    ← Reflect.point_eq]
  simp only [Reflect.vertex,Gowers.vertex,map_add,map_sum,Ext.lift_sectionRep]

theorem Data.raw4_measurable (h : Data M P Q) : Measurable (raw4 Q (M := M)) := by
  unfold raw4 Gowers.cube Reflect.same
  apply Finset.measurable_fun_prod
  intro v _
  have hu := Ext.measurable_sectionRep M
  have hv : Measurable (fun z : Param (Ext M) =>
      Q (Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1) v)) :=
    h.meas.comp ((hu.comp measurable_fst).add
      (v.measurable_fun_sum fun i _ => hu.comp (Reflect.measurable_dir i)))
  unfold Gowers.twist
  split
  · exact hv
  · exact Complex.continuous_conj.measurable.comp hv

lemma Data.square_base (h : Data M P Q) : Star.Base (Ext.μ M) (Star.square (value M Q)) :=
  ⟨h.value_meas.norm.pow_const _,fun _ => sq_nonneg _,h.integrable,h.mass⟩

lemma Data.raw4_integrable (h : Data M P Q) : Integrable (raw4 Q) (law (Ext.μ M)) :=
  Star.signed_integrable (Star.base_power h.value_meas h.frame.one h.square_base)
    h.raw4_measurable (ae_of_all _ h.raw4_bound)

#print axioms fourth
#print axioms Data.raw4_integrable

end Cyclic.Sharp.Lifted
end
