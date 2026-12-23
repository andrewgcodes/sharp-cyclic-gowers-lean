import SharpShortThickMeasure
import GowersGrid

/-! On a narrow horizontal chart, the extension carry cancels on
internal parallelograms. This suffices for affineness of the discrete
labels and does not require a global splitting of the extension. -/

noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Matrix Finset
open scoped Classical
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}

lemma active_kill (h : Active M r) (n : Z d) (hn : ∀ i : Fin d, i.val < r → n i = 0) :
    M *ᵥ n = 0 := by
  funext j
  rw [mulVec_apply,dotProduct,Pi.zero_apply]
  apply sum_eq_zero
  intro i _
  rw [Matrix.row_apply]
  rcases lt_or_ge i.val r with hi|hi
  · rw [hn i hi,mul_zero]
  · rw [h j i hi,zero_mul]

lemma carry_labels {x y u v : Ext M} (he : x+y = u+v)
    (hc : M *ᵥ (Ext.carry x.base y.base - Ext.carry u.base v.base) = 0) :
    x.label + y.label = u.label + v.label := by
  have h := congrArg Ext.label he
  rw [Ext.add_label,Ext.add_label] at h
  rw [mulVec_sub,sub_eq_zero] at hc
  rw [hc] at h
  exact sub_left_inj.mp h

lemma carry_diff {x y u v : Ext M} (he : x+y = u+v) (i : Fin d) :
    (((Ext.carry x.base y.base - Ext.carry u.base v.base) i : ℤ) : ℝ) =
      (Ext.rep x.base i - Ext.rep u.base i) + (Ext.rep y.base i - Ext.rep v.base i) := by
  have h := congrArg Ext.base he
  rw [Ext.add_base,Ext.add_base] at h
  rw [Pi.sub_apply,Int.cast_sub,Ext.carry_eq, Ext.carry_eq,h]
  ring

lemma narrow_zero {z : ℤ} {a b : ℝ} (he : (z : ℝ) = a+b)
    (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10) : z = 0 := by
  have ht : |(z : ℝ)| < 1 := by
    rw [he]
    linarith only [abs_add_le a b,ha,hb]
  rw [← Int.cast_abs] at ht
  have hz : |z| < (1:ℤ) := by exact_mod_cast ht
  rw [abs_lt] at hz
  omega

theorem nowrap_active (hM : Active M r) (hn : Narrow D r) : NoWrap D := by
  intro x hx y hy u hu v hv he
  refine carry_labels he (active_kill hM _ ?_)
  intro i hi
  exact narrow_zero (carry_diff he i) (hn x hx u hu i hi) (hn y hy v hv i hi)

def reading (N : Matrix (Fin r) (Fin d) ℤ) (x : Torus d) (i : Fin r) : ℝ :=
  ∑ j, (N i j : ℝ) * Ext.rep x j

theorem nowrap_factor (Q : Matrix (Fin m) (Fin r) ℤ) (N : Matrix (Fin r) (Fin d) ℤ)
    (hM : M = Q * N)
    (hn : ∀ x ∈ D, ∀ y ∈ D, ∀ i, |reading N x.base i - reading N y.base i| ≤ 1/10) :
    NoWrap D := by
  intro x hx y hy u hu v hv he
  let z := Ext.carry x.base y.base - Ext.carry u.base v.base
  have hz : N *ᵥ z = 0 := by
    funext i
    refine narrow_zero ?_ (hn x hx u hu i) (hn y hy v hv i)
    simp only [mulVec_apply,dotProduct,Matrix.row_apply,Int.cast_sum,Int.cast_mul,reading,
      ← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [show (z j:ℝ) = _ from carry_diff he j]
    ring
  apply carry_labels he
  change M *ᵥ z = 0
  rw [hM,← mulVec_mulVec,hz,mulVec_zero]

lemma inactive_shift (hM : Active M r) (x : Ext M) (t : Torus d)
    (ht : ∀ i : Fin d, i.val < r → t i = 0) :
    x + Ext.mk M t 0 = Ext.mk M (x.base+t) x.label := by
  have hc : M *ᵥ Ext.carry x.base t = 0 := by
    apply active_kill hM
    intro i hi
    have he : Ext.rep (x.base+t) i = Ext.rep x.base i := by
      simp [Ext.rep,ht i hi]
    have ht' : Ext.rep t i = 0 := by
      rw [show Ext.rep t i = Ext.rep 0 i from
        congrArg (fun a : UnitAddCircle => (AddCircle.equivIco 1 0 a).val) (ht i hi),Ext.rep_zero]
      rfl
    apply Int.cast_injective (α := ℝ)
    rw [Ext.carry_eq,he,ht',Int.cast_zero,add_zero,sub_self]
  apply Ext.ext <;> simp [hc]

lemma base_vertex (q : Params (Ext M)) (w : Vtx) :
    (Gowers.vertex q.1 q.2 w).base =
      Gowers.vertex (fun i => (q.1 i).base) q.2.base w := by
  let f : Ext M →+ Torus d := AddMonoidHom.mk' Ext.base (fun x y => Ext.add_base x y)
  exact (map_add f _ _).trans (congrArg (f q.2 + ·) (map_sum f q.1 w))

theorem label_affine (hw : NoWrap D) (q : Params (Ext M)) (hq : q ∈ event D) :
    Gowers.Affine (fun w => (Gowers.vertex q.1 q.2 w).label) :=
  fun w i hi => hw _ (hq _) _ (hq _) _ (hq _) _ (hq _) (Gowers.vertex_affine q.1 q.2 w i hi)

#print axioms nowrap_active
#print axioms nowrap_factor
#print axioms inactive_shift
#print axioms label_affine
end Cyclic.Sharp.Thick
end
