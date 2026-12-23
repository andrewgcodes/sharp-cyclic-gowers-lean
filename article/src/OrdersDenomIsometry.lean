import OrdersDenomCenter

/-! Choose a scaled orthonormal basis in the image of the sampling
map, then lift each basis vector to a common rational-linear probe.
This includes the zero-dimensional case. -/

noncomputable section
namespace Cyclic.Orders.Whitening
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup V] [Module ℚ V] {m R : ℕ}

variable (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V)

theorem normalized_probes :
    ∃ φ : Fin (width ν X q) → V →ₗ[ℚ] ℝ, ∀ v : WhiteSpace (width ν X q),
      ‖sample ν X q (combined φ v)‖^2 = (m:ℝ) * ‖v‖^2 := by
  let W := rows ν X q
  let b := stdOrthonormalBasis ℝ W
  have hex (j : Fin (width ν X q)) :
      ∃ f, sample ν X q f = Real.sqrt (m:ℝ) • (b j).val :=
    W.smul_mem _ (b j).property
  choose φ hφ using hex
  refine ⟨φ,fun v => ?_⟩
  have he : ∑ j, v j • b j = b.repr.symm v := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using b.sum_repr (b.repr.symm v)
  have h : sample ν X q (combined φ v) =
      Real.sqrt (m:ℝ) • W.subtype (b.repr.symm v) := by
    rw [combined,map_sum,← he,map_sum,smul_sum]
    exact sum_congr rfl fun j _ => by
      rw [map_smul,map_smul,hφ,smul_comm]
      rfl
  rw [h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _)]
  change (m:ℝ) * ‖b.repr.symm v‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

theorem sample_norm (f : V →ₗ[ℚ] ℝ) :
    ‖sample ν X q f‖^2 =
      ∑ i, ν.avg (fun ω => (f (q (X i ω)) - meanAt ν X q i f)^2) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  rw [sample_apply,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (ν.nn ω)]

theorem probe_eq (φ : Fin R → V →ₗ[ℚ] ℝ)
    (h : ∀ v : WhiteSpace R, ‖sample ν X q (combined φ v)‖^2 = (m:ℝ)*‖v‖^2)
    (v : WhiteSpace R) (hv : ‖v‖ = 1) :
    (∑ i, ν.avg (fun ω => ⟪v,centered φ ν X q i (X i ω)⟫^2)) = (m:ℝ) := by
  simp only [inner_centered,← sample_norm,h,hv,one_pow,mul_one]

theorem trace_eq (Z : Fin m → H → WhiteSpace R)
    (h : ∀ v : WhiteSpace R, ‖v‖ = 1 →
      (∑ i, ν.avg (fun ω => ⟪v,Z i (X i ω)⟫ ^ 2)) = (m:ℝ)) :
    (∑ i, ν.avg (fun ω => ‖Z i (X i ω)‖ ^ 2)) = (m:ℝ)*R := by
  have he (j : Fin R) : (∑ i, ν.avg (fun ω => (Z i (X i ω) j)^2)) = (m:ℝ) := by
    simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
      h (EuclideanSpace.single j 1) (by
        exact (PiLp.norm_single 2 (fun _ : Fin R => ℝ) j 1).trans (norm_one : ‖(1:ℝ)‖ = 1))
  calc
    _ = ∑ i, ∑ j, ν.avg (fun ω => (Z i (X i ω) j)^2) := by
      apply sum_congr rfl
      intro i _
      rw [← ν.avg_sum (fun ω j => (Z i (X i ω) j)^2)]
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    _ = (m:ℝ)*R := by rw [sum_comm]; simp [he,mul_comm]

#print axioms normalized_probes
#print axioms probe_eq
#print axioms trace_eq
end Cyclic.Orders.Whitening
end
