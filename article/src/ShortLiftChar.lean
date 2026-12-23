import CubeHierarchy
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Arithmetic of rational character lifts on finite p-groups. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short.Lift
open Cube
set_option autoImplicit false

variable {H G : Type} [AddCommGroup H] [AddCommGroup G] {d p e : ℕ}

theorem int_iff (x : ℚ) : (x : AddCircle (1:ℚ)) = 0 ↔ ∃ a : ℤ, x = (a : ℚ) := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one,eq_comm]

def reduce (z : H → Fin d → ℚ) (hz : ∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) :
    H →+ Fin d → AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun x i => (z x i : AddCircle (1:ℚ))) (by
    intro x y
    funext i
    have h := (int_iff _).mpr (hz x y i)
    simp only [defect, Pi.sub_apply, Pi.add_apply, AddCircle.coe_sub, AddCircle.coe_add,
      sub_eq_zero] at h
    exact h.symm)

theorem reduce_apply (z : H → Fin d → ℚ) (hz : ∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ))
    (x : H) (i : Fin d) : reduce z hz x i = (z x i : AddCircle (1:ℚ)) := rfl

theorem lift_integral {N : ℕ} (hann : ∀ x : H, N • x = 0) (z : H → Fin d → ℚ)
    (hz : ∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) (x : H) (i : Fin d) :
    ∃ a : ℤ, N • z x i = (a : ℚ) := by
  rw [← int_iff, AddCircle.coe_nsmul]
  change (N • reduce z hz x) i = 0
  rw [← map_nsmul,hann,map_zero]
  rfl

theorem small_torsion (hp : Nat.Prime p) {x : G} (hx : p^e • x = 0) {m : ℕ}
    (hm : 0 < m) (hmp : m < p) (h : m • x = 0) : x = 0 := by
  have hc : Nat.Coprime (p^e) m :=
    (hp.coprime_iff_not_dvd.mpr fun hd => hmp.not_ge (Nat.le_of_dvd hm hd)).pow_left e
  have ho := (Nat.Coprime.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hx) hc).eq_one_of_dvd
    (addOrderOf_dvd_of_nsmul_eq_zero h)
  simpa [ho] using addOrderOf_nsmul_eq_zero x

theorem small_injective (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0) {m : ℕ}
    (hm : 0 < m) (hmp : m < p) : Function.Injective (fun x : H => m • x) := by
  intro x y h
  apply sub_eq_zero.mp
  exact small_torsion hp (hann _) hm hmp (by rw [nsmul_sub]; exact sub_eq_zero.mpr h)

theorem char_image [Fintype H] (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (χ : H →+ G) (hne : χ ≠ 0) : p ≤ (values χ).card := by
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra! h
    exact hne (AddMonoidHom.ext fun x => h x)
  have hχ : p^e • χ x = 0 := by rw [← map_nsmul, hann, map_zero]
  let f := fun i : Fin p => i.val • χ x
  have hlt (i j : Fin p) (hlt : i < j) (he : f i = f j) : False := by
    have hh : i.val < j.val := hlt
    apply hx
    apply small_torsion hp hχ (Nat.sub_pos_of_lt hh) ((Nat.sub_le _ _).trans_lt j.isLt)
    rw [sub_nsmul _ hh.le, ← sub_eq_add_neg, sub_eq_zero]
    exact he.symm
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h he).elim
    · exact h
    · exact (hlt j i h he.symm).elim
  have hs : univ.image f ⊆ values χ := by
    apply image_subset_iff.mpr
    intro i _
    exact mem_image.mpr ⟨_,mem_univ (i.val • x),map_nsmul χ i.val x⟩
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using card_le_card hs

#print axioms reduce
#print axioms lift_integral
#print axioms small_injective
#print axioms char_image

end Cyclic.Short.Lift
end
