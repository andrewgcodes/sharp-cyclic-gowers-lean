import SharpDenomSparseEmbed
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-! The horizontal congruence has index q to the number of original
horizontal coordinates, independently of the auxiliary pair count. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}

namespace Data

variable (M : Data C t)

def horizontal : (κ → ℤ) →+ (κ → ZMod M.q) :=
  AddMonoidHom.mk' (fun x j => (x j:ZMod M.q))
    (fun _ _ => funext fun _ => Int.cast_add _ _)

theorem horizontal_surjective : Function.Surjective M.horizontal := by
  intro v
  choose z hz using fun j => ZMod.intCast_surjective (v j)
  exact ⟨z,funext hz⟩

theorem mem_horizontal (x : κ → ℤ) :
    x ∈ M.horizontal.ker ↔ ∀ j, (M.q:ℤ) ∣ x j := by
  rw [AddMonoidHom.mem_ker]
  exact ⟨fun h j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h j),
    fun h => funext fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h j)⟩

variable [Fintype κ]

theorem horizontal_index : M.horizontal.ker.index = M.q ^ Fintype.card κ := by
  let : NeZero M.q := ⟨M.q_pos.ne'⟩
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr M.horizontal_surjective]
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem cover_ker [Field R] [CharZero R] (x : κ → ℤ) (v : ι → ℤ) :
    Lattice (M.cover (fun j => (x j:R)) (fun i => (v i:R))) ↔ x ∈ M.horizontal.ker :=
  (M.cover_integer_iff x v).trans (M.mem_horizontal x).symm

end Data

#print axioms Data.horizontal_index
#print axioms Data.cover_ker
end Cyclic.Sharp.Sparse
end
