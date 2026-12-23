import SharpNetworkProjectionRank
import SharpCoordExtGroup
import SharpNetworkDiscreteProjection
import SharpPartnersQuadAC

/-! Projection of the twisted label extension to Euclidean space. On
the cover its formula is M a − k. A nonsingular minor supplies independent
output coordinates without requiring any control of their heights. -/

noncomputable section
namespace Cyclic.Sharp.Ext
open Finset Matrix Module
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {ι κ : Type} {d m n B : ℕ}

open MeasureTheory Euclid

variable {M : Matrix (Fin m) (Fin d) ℤ}

def realLabel (k : Z m) : E m := fun i => (k i:ℝ)

def realLin (M : Matrix (Fin m) (Fin d) ℤ) : E d →ₗ[ℝ] E m :=
  (M.map (fun z => (z:ℝ))).mulVecLin

lemma cast_mv (M : Matrix (Fin m) (Fin d) ℤ) (k : Z d) :
    realLabel (M *ᵥ k) = realLin M (realLabel k) := by
  funext i
  simp only [realLabel,realLin,Matrix.mulVecLin_apply,Matrix.mulVec_apply,dotProduct,
    Matrix.row_apply,Matrix.map_apply,Int.cast_sum,Int.cast_mul]

lemma cast_sum (u v : Z m) : realLabel (u+v) = realLabel u + realLabel v :=
  funext fun _ => Int.cast_add _ _

lemma cast_diff (u v : Z m) : realLabel (u-v) = realLabel u - realLabel v :=
  funext fun _ => Int.cast_sub _ _

def realProjection (M : Matrix (Fin m) (Fin d) ℤ) : Ext M →+ E m :=
  AddMonoidHom.mk' (fun x => realLin M (rep x.base) - realLabel x.label) (by
    intro x y
    have h : rep (x.base+y.base) = rep x.base + rep y.base - realLabel (carry x.base y.base) := by
      funext i
      simp only [realLabel,Pi.sub_apply,Pi.add_apply,carry_eq]
      ring
    rw [add_base,add_label,h,cast_diff,cast_sum,cast_mv,map_sub,map_add]
    abel)

lemma realProjection_lift (a : E d) (k : Z m) :
    realProjection M (lift M (a,k)) = realLin M a - realLabel k := by
  have h : rep (torus a) = a - realLabel (floorTuple a) := funext (rep_torus a)
  change realLin M (rep (lift M (a,k)).base) - realLabel (lift M (a,k)).label = _
  rw [lift_base,lift_label,h,cast_diff,cast_mv,map_sub]
  abel

lemma measurable_realProjection (M : Matrix (Fin m) (Fin d) ℤ) :
    Measurable (realProjection M) :=
  ((realLin M).continuous_of_finiteDimensional.measurable.comp
    ((measurable_rep d).comp (measurable_base M))).sub
      ((measurable_of_countable realLabel).comp (measurable_label M))

lemma selected_onto (p : Short.Pivot M.row B) :
    Function.Surjective (fun a : E d => fun i => realLin M a (p.row i)) := by
  let A := (M.map (fun z => (z:ℝ))).submatrix p.row id
  have he : A.rank = p.k := by
    apply le_antisymm A.rank_le_height
    have h := A.rank_submatrix_le id p.col
    have ht : A.submatrix id p.col = (M.map (fun z => (z:ℝ))).submatrix p.row p.col := rfl
    rw [ht,Matrix.rank_of_det_ne_zero (det_minor (R := ℝ) p),Fintype.card_fin] at h
    exact h
  have hu : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_fin]
    exact he
  exact hu

theorem euclid_surj (M : Matrix (Fin m) (Fin d) ℤ) :
    ∃ f : Ext M →+ E M.rank, Measurable f ∧ Function.Surjective f := by
  obtain ⟨p⟩ := Short.exists_pivot M.row (le_entries M)
  rw [pivot_rank_int p]
  let s := LinearMap.funLeft ℝ ℝ p.row
  refine ⟨s.toAddMonoidHom.comp (realProjection M),
    s.continuous_of_finiteDimensional.measurable.comp (measurable_realProjection M),?_⟩
  intro y
  obtain ⟨a,he⟩ := selected_onto p y
  refine ⟨lift M (a,0),?_⟩
  change s (realProjection M (lift M (a,0))) = y
  rw [realProjection_lift,show realLabel (0 : Z m) = 0 by funext i; simp [realLabel],sub_zero]
  exact he

theorem rank_bound :
    ∃ C : ℕ, ∀ {m d n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
      {σ : Measure (Ext M)} {ν : Measure (Four (Ext M))},
      2 ≤ n → σ ≪ μ M → Coupling σ ν n → M.rank ≤ C*n := by
  obtain ⟨C,hC⟩ := ac_rank
  refine ⟨C,?_⟩
  intro m d n M σ ν hn ha h
  obtain ⟨f,hf,hs⟩ := euclid_surj M
  exact hC hn _ _ (ac_projection ha f hf hs) (h.map f hf)

#print axioms realProjection_lift
#print axioms euclid_surj
#print axioms rank_bound

end Cyclic.Sharp.Ext
end
