import SharpNetworkProjectionRank
import SharpCoordExt
import Mathlib.LinearAlgebra.FreeModule.PID

/-! An integral splitting through the actual image lattice. No saturation
of the image in the codomain is needed to split the domain. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

structure Split (M : Matrix (Fin m) (Fin d) ℤ) where
  intEquiv : Z d ≃ₗ[ℤ] Z M.rank × Z (d-M.rank)
  active : Matrix (Fin m) (Fin M.rank) ℤ
  factor : ∀ x, M *ᵥ x = active *ᵥ (intEquiv x).1
  inj : Function.Injective active.mulVecLin

namespace Split

lemma raw_split (A : Z d →ₗ[ℤ] Z m) :
    ∃ e : Z d ≃ₗ[ℤ] (LinearMap.range A) × (LinearMap.ker A),
      ∀ x, (e x).1.val = A x := by
  obtain ⟨f,hf⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have h (y : LinearMap.range A) : A (f y) = y.val := by
    have he := LinearMap.congr_fun hf y
    exact congrArg Subtype.val he
  let g := LinearMap.id (R := ℤ) - f.comp A.rangeRestrict
  have hg (x) : g x ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]
    change A (x - f (A.rangeRestrict x)) = 0
    rw [map_sub,h]
    exact sub_self _
  let L := A.rangeRestrict.prod (g.codRestrict (LinearMap.ker A) hg)
  have hi : Function.Injective L := by
    intro x y he
    have h₁ : A.rangeRestrict x = A.rangeRestrict y := congrArg Prod.fst he
    have h₂ : x - f (A.rangeRestrict x) = y - f (A.rangeRestrict y) :=
      congrArg (fun z => z.2.val) he
    rw [h₁] at h₂
    exact sub_left_injective h₂
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    have he : A.rangeRestrict (f x + y.val) = x := by
      apply Subtype.ext
      change A (f x + y.val) = _
      rw [map_add,h,LinearMap.mem_ker.mp y.property,add_zero]
    refine ⟨f x + y.val,Prod.ext he (Subtype.ext ?_)⟩
    change f x + y.val - f (A.rangeRestrict (f x + y.val)) = y.val
    rw [he,add_sub_cancel_left]
  exact ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,fun _ => rfl⟩

theorem exists_split (M : Matrix (Fin m) (Fin d) ℤ) : Nonempty (Split M) := by
  obtain ⟨e,he⟩ := raw_split M.mulVecLin
  have hdim := e.finrank_eq
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at hdim
  have hn : Module.finrank ℤ (LinearMap.ker M.mulVecLin) = d - M.rank := by
    change d = M.rank + Module.finrank ℤ (LinearMap.ker M.mulVecLin) at hdim
    exact (congrArg (fun n => n-M.rank) hdim).trans (Nat.add_sub_cancel_left _ _) |>.symm
  let b : LinearMap.range M.mulVecLin ≃ₗ[ℤ] Z M.rank :=
    (Module.finBasis ℤ (LinearMap.range M.mulVecLin)).equivFun
  let c := (Module.finBasisOfFinrankEq ℤ (LinearMap.ker M.mulVecLin) hn).equivFun
  let L := (LinearMap.range M.mulVecLin).subtype.comp b.symm.toLinearMap
  let V := LinearMap.toMatrix' L
  refine ⟨e.trans (b.prodCongr c),V,?_,?_⟩
  · intro x
    rw [LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,LinearMap.toMatrix'_mulVec]
    change M.mulVecLin x = (b.symm (b (e x).1)).val
    rw [b.symm_apply_apply,he]
  · intro x y h
    change LinearMap.toMatrix' L *ᵥ x = LinearMap.toMatrix' L *ᵥ y at h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact b.symm.injective (Subtype.ext h)

def choose (M : Matrix (Fin m) (Fin d) ℤ) : Split M := Classical.choice (exists_split M)

variable (u : Split M)

lemma kernel (x : Z d) : M *ᵥ x = 0 ↔ (u.intEquiv x).1 = 0 := by
  rw [u.factor]
  exact u.inj.eq_iff' (map_zero _)

lemma inverse_factor (a : Z M.rank) (b : Z (d-M.rank)) :
    M *ᵥ u.intEquiv.symm (a,b) = u.active *ᵥ a := by
  rw [u.factor,u.intEquiv.apply_symm_apply]

lemma active_rank : u.active.rank = M.rank := by
  exact (LinearMap.finrank_range_of_inj u.inj).trans (by rw [Module.finrank_pi,Fintype.card_fin])

#print axioms exists_split
#print axioms kernel
#print axioms active_rank

end Split
end Cyclic.Sharp
end
