import NetworkDilationCarry

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

open Matrix
variable {ι : Type} {w : ι → Vec d} (b : Short.Pivot w n) (v : ι → Vec k)

def transferMatrix : IMat k d := (b.C * Matrix.of (fun i => v (b.row i)))ᵀ

lemma transfer_bound (hv : ∀ i, Small m (v i)) (i j) :
    ((transferMatrix b v) i j).natAbs ≤ d * (Short.height d n * m) :=
  (b.num_le_of (fun t => v t i) (fun t => hv t i) j).trans (Nat.mul_le_mul_right _ b.le)

lemma transfer_apply (z : Q d) :
    mapQ (transferMatrix b v) z =
      (z ᵥ* (b.C.map (fun a => (a:ℚ)))) ᵥ* (Matrix.of (fun i => rat (v (b.row i)))) := by
  rw [mapQ,mulVecLin_apply,transferMatrix,transpose_map,mulVec_transpose,vecMul_vecMul]
  congr 1
  ext i j
  simp [map_apply,mul_apply,rat]

variable [Module ℚ V]

theorem transfer_readout (A : Read d V) (P : Read k V)
    (h : ∀ i, A (rat (w i)) = P (rat (v i))) (z : Q d) :
    b.D • A z = A (mapQ b.proj z) + P (mapQ (transferMatrix b v) z) := by
  rw [transfer_apply,mapQ,mulVecLin_apply,b.proj_rat,map_sub,map_smul,Nat.cast_smul_eq_nsmul]
  have he (u : Fin b.k → ℚ) :
      A (u ᵥ* b.R.map (fun a => (a:ℚ))) =
        P (u ᵥ* (Matrix.of (fun i => rat (v (b.row i))))) := by
    rw [vecMul_eq_sum,vecMul_eq_sum,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (u i • ·) (h (b.row i))
  rw [he,sub_add_cancel]

/-- One scaled projector and one transfer matrix for all within-tag differences. -/
theorem split_readout (A : Read d V) (P : Read k V) (hw : ∀ i, Small n (w i))
    (hv : ∀ i, Small m (v i)) (h : ∀ i, A (rat (w i)) = P (rat (v i))) :
    ∃ (D : ℕ) (Q : IMat d d) (M : IMat k d), 0 < D ∧ D ≤ Short.height d n ∧
      (∀ i j, (Q i j).natAbs ≤ Short.bound d n) ∧
      (∀ i j, (M i j).natAbs ≤ d * (Short.height d n * m)) ∧
      (∀ i, mapQ Q (rat (w i)) = 0) ∧
      ∀ z, D • A z = A (mapQ Q z) + P (mapQ M z) := by
  obtain ⟨b⟩ := Short.exists_pivot w hw
  refine ⟨b.D,b.proj,transferMatrix b v,b.D_pos,b.D_le,b.proj_le,transfer_bound b v hv,
    ?_,transfer_readout b v A P h⟩
  intro i
  exact (b.proj_zero_iff _).mpr (Submodule.subset_span (Set.mem_range_self i))

#print axioms split_readout

end Cyclic.Network.Dilation
end
