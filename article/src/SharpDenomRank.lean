import SharpDefs
import ShortProjection

/-! Integer endomorphisms of the frequency lattice and their rational
kernels. Dropping X and then the image of Y loses at most their total rank. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise Matrix
set_option autoImplicit false

variable {p d : ℕ}


theorem rank_empty : rank (∅ : Finset (Z d)) = 0 := by
  simp [rank]

namespace Denom

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def height (S : Finset (Z d)) : ℕ := S.sup fun k => univ.sup fun i => (k i).natAbs

theorem le_height {S : Finset (Z d)} {k : Z d} (hk : k ∈ S) (i : Fin d) :
    (k i).natAbs ≤ height S :=
  (Finset.le_sup (f := fun j => (k j).natAbs) (mem_univ i)).trans
    (Finset.le_sup (f := fun v => univ.sup fun j => (v j).natAbs) hk)

def space (S : Finset (Z d)) : Submodule ℚ (VecQ d) :=
  Submodule.span ℚ (rat '' (S : Set (Z d)))

def integral (P : Mat d) : Z d →+ Z d := P.mulVecLin.toAddMonoidHom
def rational (P : Mat d) : VecQ d →ₗ[ℚ] VecQ d := (P.map fun x => (x:ℚ)).mulVecLin

theorem rat_integral (P : Mat d) (v : Z d) : rat (integral P v) = rational P (rat v) := by
  funext i
  exact (Int.castRingHom ℚ).map_mulVec P v i

theorem exists_matrix (X : Finset (Z d)) :
    ∃ P : Mat d, LinearMap.ker (rational P) = space X := by
  obtain ⟨P,_,h⟩ := Short.short_projection (fun x : X => x.1)
    (B := height X) (fun x i => le_height x.property i)
  refine ⟨P,?_⟩
  rw [space,Set.image_eq_range]
  exact h

def projection (X : Finset (Z d)) : Mat d := (exists_matrix X).choose

theorem projection_ker (X : Finset (Z d)) :
    LinearMap.ker (rational (projection X)) = space X := (exists_matrix X).choose_spec

theorem kills_integral {X : Finset (Z d)} {v : Z d} (hv : v ∈ X) :
    integral (projection X) v = 0 := by
  have h : rat v ∈ LinearMap.ker (rational (projection X)) := by
    rw [projection_ker]
    exact Submodule.subset_span (Set.mem_image_of_mem rat hv)
  rw [LinearMap.mem_ker,← rat_integral] at h
  funext i
  exact Int.cast_eq_zero.mp (show (↑(integral (projection X) v i):ℚ) = 0 from congrFun h i)

theorem image_space (P : Mat d) (S : Finset (Z d)) :
    space (S.image (integral P)) = (space S).map (rational P) := by
  rw [space,space,Finset.coe_image,Submodule.map_span,Set.image_image,Set.image_image]
  simp only [rat_integral]

theorem rank_image (P : Mat d) (S : Finset (Z d)) :
    rank (S.image (integral P)) ≤ rank S := by
  change Module.finrank ℚ (space (S.image (integral P))) ≤ Module.finrank ℚ (space S)
  rw [image_space]
  exact Submodule.finrank_map_le _ _

theorem rank_lift (X S : Finset (Z d)) :
    rank S ≤ rank X + rank (S.image (integral (projection X))) := by
  let f := rational (projection X)
  let U := space S
  have hk : (f.domRestrict U).ker.map U.subtype ≤ space X := by
    rw [LinearMap.ker_domRestrict]
    apply Submodule.map_le_iff_le_comap.mpr
    rw [show f.ker = space X from projection_ker X]
  have h := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at h
  change Module.finrank ℚ U ≤ Module.finrank ℚ (space X) +
    Module.finrank ℚ (space (S.image (integral (projection X))))
  rw [image_space,← (f.domRestrict U).finrank_range_add_finrank_ker,
    LinearMap.range_domRestrict,add_comm]
  exact Nat.add_le_add_right h _

def second (X Y : Finset (Z d)) := Y.image (integral (projection X))

def combined (X Y : Finset (Z d)) : Z d →+ Z d :=
  (integral (projection (second X Y))).comp (integral (projection X))

theorem rank_combined (X Y S W : Finset (Z d)) :
    rank (S.filter (fun m => combined X Y m ∈ W)) ≤ rank X + rank Y + rank W := by
  let R := S.filter (fun m => combined X Y m ∈ W)
  let T := R.image (integral (projection X))
  have he : T.image (integral (projection (second X Y))) ⊆ W := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hk).2
  have hm : rank (T.image (integral (projection (second X Y)))) ≤ rank W :=
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr he)))
  have hy : rank (second X Y) ≤ rank Y := rank_image _ _
  rw [add_assoc]
  exact (rank_lift X R).trans (Nat.add_le_add_left
    ((rank_lift (second X Y) T).trans (Nat.add_le_add hy hm)) _)

#print axioms rank_empty
#print axioms projection_ker
#print axioms rank_combined

end Denom
end Cyclic.Sharp
end
