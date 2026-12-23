import ShortBasic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID

/-! An integral affine rank bound gives the corresponding rational linear
rank bound after translation, with at most one extra basis element. -/
noncomputable section
namespace Cyclic.Coord.Rank
open Finset Module
set_option autoImplicit false
variable {d : ℕ}

def ratMap : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) where
  toFun := Short.rat
  map_add' x y := by ext; simp [Short.rat]
  map_smul' a x := by ext; simp [Short.rat]

lemma generators (W : Submodule ℤ (Fin d → ℤ)) :
    ∃ T : Finset (Fin d → ℚ), T.card ≤ finrank ℤ W ∧
      ∀ z ∈ W, Short.rat z ∈ Submodule.span ℚ (T : Set (Fin d → ℚ)) := by
  let b := Module.finBasis ℤ W
  let f : Fin (finrank ℤ W) → Fin d → ℚ := fun i => ratMap (b i)
  let T := univ.image f
  refine ⟨T,by simpa using (card_image_le (s := univ) (f := f)),?_⟩
  intro z hz
  let v : W := ⟨z,hz⟩
  let φ := ratMap.comp W.subtype
  change φ v ∈ _
  rw [← b.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.subset_span (show φ (b i) ∈ (T : Set _) from mem_image_of_mem f (mem_univ i)))

lemma span_rank {H : Type} {S : Finset (H × (Fin d → ℤ))} {B : Set (Fin d → ℤ)}
    (hB : B.Nonempty) (t : Fin d → ℤ) (hs : ∀ x ∈ S, x.2 - t ∈ B) :
    finrank ℚ (Submodule.span ℚ (Set.range (fun x : ↥S => Short.rat x.val.2))) ≤
      finrank ℤ (vectorSpan ℤ B) + 1 := by
  obtain ⟨u,hu⟩ := hB
  obtain ⟨T,hT,hW⟩ := generators (vectorSpan ℤ B)
  let b := Short.rat (u+t)
  let F := insert b T
  have hb : b ∈ Submodule.span ℚ (F : Set (Fin d → ℚ)) :=
    Submodule.subset_span (mem_insert_self b T)
  have hle : Submodule.span ℚ (Set.range (fun x : ↥S => Short.rat x.val.2)) ≤
      Submodule.span ℚ (F : Set (Fin d → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hw : x.val.2 - t - u ∈ vectorSpan ℤ B := vsub_mem_vectorSpan ℤ (hs x.val x.property) hu
    have hsub : (T : Set (Fin d → ℚ)) ⊆ ↑F := fun _ h => mem_insert_of_mem h
    have hW' : Short.rat (x.val.2 - t - u) ∈ Submodule.span ℚ (F : Set (Fin d → ℚ)) :=
      (Submodule.span_mono (R := ℚ) hsub) (hW (x.val.2 - t - u) hw)
    have h := (Submodule.span ℚ (F : Set (Fin d → ℚ))).add_mem hW' hb
    have he : Short.rat (x.val.2 - t - u) + b = Short.rat x.val.2 := by
      ext i; simp [b,Short.rat]; ring
    rw [he] at h
    exact h
  apply (Submodule.finrank_mono hle).trans
  exact (finrank_span_finset_le_card (R := ℚ) F).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right hT 1))

#print axioms generators
#print axioms span_rank
end Cyclic.Coord.Rank
