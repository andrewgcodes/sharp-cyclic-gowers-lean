import OrdersCoefficientsDefs
import NetworkRankLift
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! One linear coordinate map, bounded also off the span of the
sample. This is essential when removing the residual of a short lift. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Matrix Short
open scoped Classical BigOperators
set_option autoImplicit false

variable {I : Type} {d L : ℕ}

theorem basis_map (hL : 2 ≤ L) (hd : d ≤ L) (v : I → Fin d → ℚ)
    (hv : ∀ i, SmallVec (2^L) (v i)) :
    ∃ k ≤ d, ∃ (u : Fin k ↪ I) (M : (Fin d → ℚ) →ₗ[ℚ] (Fin k → ℚ)),
      (∀ x, SmallVec (2^L) x → SmallVec (2^(L^6)) (M x)) ∧
      ∀ x ∈ Submodule.span ℚ (Set.range v), ∑ i, M x i • v (u i) = x := by
  unfold SmallVec at hv
  choose q Z hq hq' hz he using hv
  obtain ⟨p⟩ := exists_pivot Z hz
  let f : (Fin d → ℚ) →ₗ[ℚ] (Fin p.k → ℚ) := (p.C.map (fun z => (z:ℚ))).vecMulLinear
  let M : (Fin d → ℚ) →ₗ[ℚ] (Fin p.k → ℚ) := LinearMap.pi (fun i =>
    ((q (p.row i):ℚ)/(p.D:ℚ)) • (LinearMap.proj i).comp f)
  have hm (x) (i) : M x i = ((q (p.row i):ℚ)/(p.D:ℚ)) * f x i := rfl
  have hf (z : Fin d → ℤ) (i) : f (rat z) i = (p.coeff z i : ℚ) := by
    simp only [f,vecMulLinear_apply,Pivot.coeff_apply,Int.cast_sum,Int.cast_mul]
    rfl
  refine ⟨p.k,p.le,p.row,M,?_,?_⟩
  · rintro x ⟨m,z,hpos,hb,hz',he'⟩
    have hD := p.D_ne
    have h₀ := basis_bound (d := d) hL hd (le_refl (2^L))
    refine ⟨m*p.D,fun i => (q (p.row i):ℤ)*p.coeff z i,Nat.mul_pos hpos p.D_pos,
      (Nat.mul_le_mul hb (p.D_le.trans height_le_bound)).trans h₀,?_,?_⟩
    · intro i
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact (Nat.mul_le_mul (hq' _) (p.coeff_le z hz' i)).trans h₀
    · funext i
      have hfi : (m:ℚ) * f x i = ↑(p.coeff z i) := by
        rw [← hf,← he',map_smul,Pi.smul_apply,smul_eq_mul]
      simp only [rat,Pi.smul_apply,smul_eq_mul,hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,
        ← hfi]
      field_simp
  · intro x hx
    rw [← span_rescale v Z q hq he] at hx
    have hp := p.reconstruct_rat x hx
    rw [vecMul_eq_sum] at hp
    apply (smul_right_injective (Fin d → ℚ) p.D_ne)
    dsimp only
    rw [smul_sum]
    refine (sum_congr rfl ?_).trans hp
    intro i _
    change (p.D:ℚ) • (M x i • v (p.row i)) = f x i • rat (Z (p.row i))
    rw [hm,← he,smul_smul,smul_smul]
    congr 1
    field_simp [p.D_ne]

#print axioms basis_map
end Cyclic.Orders.Coefficients
end
