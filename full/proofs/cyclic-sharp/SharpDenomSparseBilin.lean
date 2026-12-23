import SharpDenomSparseEmbed
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Wedge formulas for rational alternating bilinear forms, including
scalar extension to the reals with the same integer functionals. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}

variable [Fintype κ]

theorem bil_swap [CommRing R] (E : Matrix κ κ ℤ) (x y : κ → R) :
    bil Eᵀ x y = bil E y x := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem wedge_eval [Field R] [CharZero R] (B : Matrix κ κ ℚ)
    (a b : Fin r → κ → ℤ) (q : ℕ)
    (h : ∀ j k, (q:ℚ)^2 * B j k = ∑ u, ((a u j:ℚ)*b u k - (a u k:ℚ)*b u j))
    (x y : κ → R) :
    (q:R)^2 * rationalBil B x y =
      ∑ u, (lin (a u) x * lin (b u) y - lin (a u) y * lin (b u) x) := by
  rw [sum_sub_distrib,← bil_cross,← bil_cross,← bil_swap _ x y,← bil_sub]
  unfold rationalBil bil
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have he : (q:R)^2 * (B j k:R) =
      ((cross a b - (cross a b)ᵀ) j k:R) := by
    have hh := congrArg (fun u : ℚ => (u:R)) (h j k)
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sum,Rat.cast_sub,
      Rat.cast_intCast,Matrix.sub_apply,Matrix.transpose_apply,cross,Matrix.of_apply,
      Int.cast_sub,Int.cast_sum,Int.cast_mul,sum_sub_distrib] using hh
  rw [← he]
  ring

theorem alternating_eval [Fintype ι] (B : ι → Matrix κ κ ℚ) (t : ι → ℕ)
    (halt : ∀ i, (B i)ᵀ = -B i) (hr : ∀ i, (B i).rank ≤ t i) :
    ∃ q : ℕ, 0 < q ∧ ∃ a b : ∀ i, Fin (t i) → κ → ℤ,
      ∀ (R : Type) [Field R] [CharZero R] (i : ι) (x y : κ → R),
        (q:R)^2 * rationalBil (B i) x y =
          ∑ u, (lin (a i u) x * lin (b i u) y - lin (a i u) y * lin (b i u) x) := by
  obtain ⟨q,hq,a,b,h⟩ := alternating B t halt hr
  exact ⟨q,hq,a,b,fun _ _ _ i => wedge_eval _ _ _ _ (h i)⟩

open LinearMap (BilinForm)

theorem matrix_rank_le (B : BilinForm ℚ (κ → ℚ)) :
    (BilinForm.toMatrix' B).rank ≤ Module.finrank ℚ (LinearMap.range B) := by
  let F : Module.Dual ℚ (κ → ℚ) →ₗ[ℚ] (κ → ℚ) :=
    { toFun := fun f j => f (Pi.single j 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Matrix.rank_eq_finrank_span_row]
  apply le_trans _ (Submodule.finrank_map_le F (LinearMap.range B))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine Submodule.mem_map.mpr ⟨B (Pi.single j 1),LinearMap.mem_range_self B _,?_⟩
  funext k
  exact (LinearMap.BilinForm.toMatrix'_apply B j k).symm

theorem rationalBil_toMatrix (B : BilinForm ℚ (κ → ℚ)) (x y : κ → ℚ) :
    rationalBil (BilinForm.toMatrix' B) x y = B x y := by
  have h := Matrix.toBilin'_apply (BilinForm.toMatrix' B) x y
  rw [Matrix.toBilin'_toMatrix'] at h
  rw [h]
  unfold rationalBil
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [Rat.cast_id,mul_comm _ (x j)]

theorem alternating_bilinear [Fintype ι] (B : ι → BilinForm ℚ (κ → ℚ)) (t : ι → ℕ)
    (halt : ∀ i, (B i).IsAlt) (hr : ∀ i, Module.finrank ℚ (LinearMap.range (B i)) ≤ t i) :
    ∃ q : ℕ, 0 < q ∧ ∃ a b : ∀ i, Fin (t i) → κ → ℤ,
      ∀ (i : ι) (x y : κ → ℚ), (q:ℚ)^2 * B i x y =
        ∑ u, (lin (a i u) x * lin (b i u) y - lin (a i u) y * lin (b i u) x) := by
  let M := fun i => BilinForm.toMatrix' (B i)
  have hm (i) : (M i)ᵀ = -M i := by
    ext j k
    simp only [M,Matrix.transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix'_apply]
    exact ((halt i).neg_eq _ _).symm
  obtain ⟨q,hq,a,b,h⟩ :=
    alternating_eval M t hm (fun i => (matrix_rank_le (B i)).trans (hr i))
  refine ⟨q,hq,a,b,?_⟩
  intro i x y
  simpa only [M,rationalBil_toMatrix] using h ℚ i x y

#print axioms alternating_eval
#print axioms alternating_bilinear
end Cyclic.Sharp.Sparse
end
