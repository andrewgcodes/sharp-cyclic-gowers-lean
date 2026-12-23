import SharpNetworkProjectionReal
import SharpNetworkDiscrete
import SharpDenomRank

/-! The discrete coordinate of the twisted extension modulo the saturated
integer image. The integer projection is allowed to have nonprimitive
image. Its kernel is exactly the required rational subspace. -/

noncomputable section
namespace Cyclic.Sharp.Ext
open Finset Matrix Module
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {ι κ : Type} {d m n B : ℕ}

open MeasureTheory Euclid
open scoped ENNReal

variable {M : Matrix (Fin m) (Fin d) ℤ}

def columnSpace (M : Matrix (Fin m) (Fin d) ℤ) : Submodule ℚ (VecQ m) :=
  (M.map (fun a => (a:ℚ))).mulVecLin.range

theorem columnSpace_rank (M : Matrix (Fin m) (Fin d) ℤ) :
    finrank ℚ (columnSpace M) = M.rank := rank_rat M

def projectionMatrix (M : Matrix (Fin m) (Fin d) ℤ) : Denom.Mat m :=
  Denom.projection (univ.image M.col)

theorem discrete_kernel (M : Matrix (Fin m) (Fin d) ℤ) :
    (Denom.rational (projectionMatrix M)).ker = columnSpace M := by
  rw [projectionMatrix,Denom.projection_ker,columnSpace,Matrix.range_mulVecLin,
    Denom.space,coe_image,coe_univ,Set.image_univ,← Set.range_comp]
  rfl

lemma discrete_zero (M : Matrix (Fin m) (Fin d) ℤ) (k : Z m) :
    Denom.integral (projectionMatrix M) k = 0 ↔ rat k ∈ columnSpace M := by
  rw [← discrete_kernel,LinearMap.mem_ker,← Denom.rat_integral]
  exact ⟨fun e => by rw [e]; funext i; simp [rat],
    fun e => funext fun i => Int.cast_eq_zero.mp
      (show (↑(Denom.integral (projectionMatrix M) k i):ℚ) = 0 from congrFun e i)⟩

lemma kills_columns (M : Matrix (Fin m) (Fin d) ℤ) (v : Z d) :
    Denom.integral (projectionMatrix M) (M *ᵥ v) = 0 := by
  rw [discrete_zero]
  exact ⟨rat v,funext fun i => ((Int.castRingHom ℚ).map_mulVec M v i).symm⟩

def discreteProjection (M : Matrix (Fin m) (Fin d) ℤ) : Ext M →+ Z m :=
  AddMonoidHom.mk' (fun x => Denom.integral (projectionMatrix M) x.label) (by
    intro x y
    rw [add_label,map_sub,map_add,kills_columns,sub_zero])

theorem measurable_discreteProjection (M : Matrix (Fin m) (Fin d) ℤ) :
    Measurable (discreteProjection M) :=
  (measurable_of_countable (Denom.integral (projectionMatrix M))).comp (measurable_label M)

lemma discreteProjection_apply (x : Ext M) :
    discreteProjection M x = Denom.integral (projectionMatrix M) x.label := rfl

theorem discreteProjection_lift (a : E d) (k : Z m) :
    discreteProjection M (lift M (a,k)) = Denom.integral (projectionMatrix M) k := by
  rw [discreteProjection_apply,lift_label,map_sub,kills_columns,sub_zero]

theorem discrete_eq_iff (x y : Ext M) :
    discreteProjection M x = discreteProjection M y ↔ rat (x.label-y.label) ∈ columnSpace M := by
  rw [discreteProjection_apply,discreteProjection_apply,← sub_eq_zero,← map_sub,discrete_zero]

def pulled (M : Matrix (Fin m) (Fin d) ℤ) (W : Finset (Z m)) : Submodule ℚ (VecQ m) :=
  (Denom.space W).comap (Denom.rational (projectionMatrix M))

theorem columnSpace_le_pulled (M : Matrix (Fin m) (Fin d) ℤ) (W : Finset (Z m)) :
    columnSpace M ≤ pulled M W := by
  rw [← discrete_kernel]
  intro v hv
  rw [pulled,Submodule.mem_comap,LinearMap.mem_ker.mp hv]
  exact Submodule.zero_mem _

theorem pulled_rank (M : Matrix (Fin m) (Fin d) ℤ) (W : Finset (Z m)) :
    finrank ℚ (pulled M W) ≤ M.rank + Sharp.rank W := by
  let U := pulled M W
  let P := Denom.rational (projectionMatrix M)
  have hk : (P.domRestrict U).ker.map U.subtype ≤ P.ker := by
    rw [LinearMap.ker_domRestrict]
    exact Submodule.map_comap_le _ _
  have he := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq,show P.ker = columnSpace M from discrete_kernel M,
    columnSpace_rank] at he
  rw [← (P.domRestrict U).finrank_range_add_finrank_ker,LinearMap.range_domRestrict,add_comm]
  exact Nat.add_le_add he (Submodule.finrank_mono (Submodule.map_comap_le P (Denom.space W)))

variable {σ : Measure (Ext M)} {ν : Measure (Four (Ext M))}

theorem discrete_capture (h : Coupling σ ν n) (hn : 2 ≤ n) :
    ∃ W : Finset (Z m), Sharp.rank W ≤ 142722*n ∧
      ENNReal.ofReal (eps (142722*n)) ≤ σ (discreteProjection M ⁻¹' (W : Set (Z m))) :=
  h.discrete_map hn (discreteProjection M) (measurable_discreteProjection M)

theorem subspace_capture (h : Coupling σ ν n) (hn : 2 ≤ n) :
    ∃ U : Submodule ℚ (VecQ m), columnSpace M ≤ U ∧ finrank ℚ U ≤ M.rank + 142722*n ∧
      ENNReal.ofReal (eps (142722*n)) ≤ σ {x | rat x.label ∈ U} := by
  obtain ⟨W,hr,hW⟩ := discrete_capture h hn
  refine ⟨pulled M W,columnSpace_le_pulled M W,
    (pulled_rank M W).trans (Nat.add_le_add_left hr M.rank),hW.trans (measure_mono ?_)⟩
  intro x hx
  change rat x.label ∈ pulled M W
  rw [pulled,Submodule.mem_comap,← Denom.rat_integral]
  exact Submodule.subset_span (Set.mem_image_of_mem rat hx)

theorem combined_capture :
    ∃ C : ℕ, ∀ {m d n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
      {σ : Measure (Ext M)} {ν : Measure (Four (Ext M))},
      2 ≤ n → σ ≪ μ M → Coupling σ ν n →
      ∃ U : Submodule ℚ (VecQ m), columnSpace M ≤ U ∧ finrank ℚ U ≤ C*n ∧
        ENNReal.ofReal (eps (142722*n)) ≤ σ {x | rat x.label ∈ U} := by
  obtain ⟨C,hC⟩ := rank_bound
  refine ⟨C+142722,?_⟩
  intro m d n M σ ν hn ha h
  obtain ⟨U,hu,hr,hμ⟩ := subspace_capture h hn
  rw [add_mul]
  exact ⟨U,hu,hr.trans (Nat.add_le_add_right (hC hn ha h) _),hμ⟩

#print axioms discrete_eq_iff
#print axioms discrete_capture
#print axioms subspace_capture
#print axioms combined_capture
#print axioms rank_bound

end Cyclic.Sharp.Ext
end
