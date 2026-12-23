import OrdersCatalogueModel

/-! The fit tests and endpoint tests stay inside the same
outer box. For this it suffices to sample on one side of zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset Rectify
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {J : Type} [Fintype J]

def outer (T : J → ℕ) := fun i => T i/4
def narrow (T : J → ℕ) := inner (inner T)

theorem inside_small (T : J → ℕ) (z : Sample (narrow T)) :
    Within (inner T) (base z) := by
  apply (central (inner T)).subset
  intro i
  simp only [base,Int.natAbs_natCast]
  exact Nat.le_of_lt_succ (z i).isLt

theorem move_small (T : J → ℕ) {k} (hk : Within (inner (narrow T)) k) :
    Shift (base (H:=narrow T)) k := by
  apply translation _ _ _ hk
  intro i
  have h := Nat.mul_div_le (narrow T i) (1000*Fintype.card J)
  exact (Nat.mul_le_mul_right _ (show 200*Fintype.card J ≤ 1000*Fintype.card J by omega)).trans h

theorem move_inside (T : J → ℕ) {k} (hk : Within (inner (narrow T)) k)
    (z : Sample (narrow T)) : Within T (k+base z) := by
  have hk' := (central (inner T)).subset k ((central (narrow T)).subset _ hk)
  intro i
  have hh : 2*inner T i ≤ T i :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 1000*Fintype.card J by
      have : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
      omega)).trans (Nat.mul_div_le _ _)
  rw [Pi.add_apply]
  have h := inside_small T z i
  have h' := hk' i
  omega

end Cyclic.Orders.Joint.Catalogue
end
