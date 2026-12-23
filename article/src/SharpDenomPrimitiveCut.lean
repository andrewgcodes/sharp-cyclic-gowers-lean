import SharpDenomPrimitive
import SharpDenomSparseFactor

/-! Prescribing an arbitrary rational direction space by at most its
codimension many integer frequencies. -/

noncomputable section
namespace Cyclic.Sharp
open Coord Vertical
open scoped Classical Matrix Pointwise
set_option autoImplicit false
variable {d s r m k : ℕ}

namespace Primitive

open Finset Module

theorem annihilator (T : Submodule ℚ (VecQ d)) :
    ∃ a : Fin (Nil.codim T) → Z d, ∀ x, x ∈ T ↔ ∀ j, rat (a j) ⬝ᵥ x = 0 := by
  let e := (Module.finBasis ℚ (VecQ d ⧸ T)).equivFun
  let F : VecQ d →ₗ[ℚ] VecQ (Nil.codim T) := e.toLinearMap.comp T.mkQ
  let P := LinearMap.toMatrix' F
  obtain ⟨q,hq,hd⟩ := Sparse.clear_array (fun t : Fin (Nil.codim T) × Fin d => P t.1 t.2)
  choose A hA using hd q dvd_rfl
  let a := fun j k => A (j,k)
  have h (x : VecQ d) (j) : rat (a j) ⬝ᵥ x = (q:ℚ)*F x j := by
    conv_rhs => rw [← LinearMap.toMatrix'_mulVec F x]
    rw [Matrix.mulVec_apply,dotProduct,dotProduct,mul_sum]
    apply sum_congr rfl
    intro k _
    change (A (j,k):ℚ) * x k = q*(P j k * x k)
    rw [hA,mul_assoc]
  refine ⟨a,fun x => ?_⟩
  have he : F x = 0 ↔ x ∈ T :=
    (e.injective.eq_iff' (map_zero _)).trans (Submodule.Quotient.mk_eq_zero T)
  rw [← he]
  have hh : (q:ℚ) ≠ 0 := by positivity
  simp only [h,mul_eq_zero,hh,false_or]
  exact ⟨fun h j => congrFun h j,fun h => funext h⟩

theorem rank_rows (a : Fin r → Z d) :
    rank (univ.image a) ≤ r := by
  rw [rank,coe_image,coe_univ,Set.image_univ,← Set.range_comp]
  exact (finrank_range_le_card (R := ℚ) _).trans_eq (Fintype.card_fin _)

theorem split_K_annihilates {W : Finset (Z d)} (u : Split (Split.freq W))
    {v : Z d} (hv : v ∈ W) {x : VecQ d} (hx : x ∈ (ofSplit u).K) :
    rat v ⬝ᵥ x = 0 := by
  obtain ⟨j,rfl⟩ := Split.row_of_mem hv
  obtain ⟨y,rfl⟩ := hx
  have he := congrFun (u.real_kernel (realQ y)) j
  rw [← ofSplit_re u, re_rat] at he
  apply (Rat.cast_eq_zero (α := ℝ)).mp
  simp only [rat,dotProduct,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  exact he

theorem cutting (T : Submodule ℚ (VecQ d)) :
    ∃ V : Finset (Z d), rank V ≤ Nil.codim T ∧
      ∀ W ⊇ V, ∀ u : Split (Split.freq W), (ofSplit u).K ≤ T := by
  obtain ⟨a,ha⟩ := annihilator T
  refine ⟨univ.image a,rank_rows a,?_⟩
  intro W hw u x hx
  exact (ha x).mpr (fun j => split_K_annihilates u (hw (mem_image_of_mem a (mem_univ j))) hx)

theorem cutting_real (T : Submodule ℚ (VecQ d)) :
    ∃ V : Finset (Z d), rank V ≤ Nil.codim T ∧
      ∀ W ⊇ V, ∀ u : Split (Split.freq W), ∀ x, u.realEquiv.symm (0,x) ∈ realSpace T := by
  obtain ⟨V,hv,h⟩ := cutting T
  refine ⟨V,hv,?_⟩
  intro W hw u x
  apply realSpace_mono (h W hw u)
  rw [← (ofSplit u).range_eq]
  exact LinearMap.mem_range_self _ x

theorem split_codim {W : Finset (Z d)} (u : Split (Split.freq W)) :
    Nil.codim (ofSplit u).K = rank W := by
  have h := (Split.freq W).rank_le_card_width
  rw [Fintype.card_fin] at h
  rw [codim, Nat.sub_sub_self h, Split.freq_rank]

theorem nested_codim {W : Finset (Z d)} (u : Split (Split.freq W))
    {L : Finset (Z (d-(Split.freq W).rank))} (v : Split (Split.freq L)) :
    Nil.codim ((ofSplit u).comp (ofSplit v)).K = rank W + rank L := by
  rw [comp_codim,split_codim,split_codim]

theorem nested_cutting (T : Submodule ℚ (VecQ d)) :
    ∃ V : Finset (Z d), rank V ≤ Nil.codim T ∧
      ∀ W ⊇ V, ∀ u : Split (Split.freq W),
      ∀ L : Finset (Z (d-(Split.freq W).rank)), ∀ v : Split (Split.freq L),
      let i := (ofSplit u).comp (ofSplit v)
      i.K ≤ T ∧ Nil.codim i.K = rank W + rank L ∧ i.re.range = realSpace i.K ∧
        ∀ x, i.re x = u.realEquiv.symm (0,v.realEquiv.symm (0,x)) := by
  obtain ⟨V,hv,h⟩ := cutting T
  exact ⟨V,hv,fun W hw u _ v => ⟨((ofSplit u).comp_K_le _).trans (h W hw u),
    nested_codim u v,range_eq _,fun _ => rfl⟩⟩

#print axioms cutting
#print axioms cutting_real
#print axioms nested_cutting
end Primitive
end Cyclic.Sharp
end
