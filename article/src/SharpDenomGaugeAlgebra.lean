import SharpDenomGaugeDefs

/-! The cocycle identities before and after restriction. Pairing the
associator against the top character identifies its failure to be a
cocycle precisely with the action of the third input. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


theorem C_add_left (x y z : Horiz G) : C G (x+y) z = C G x z + C G y z := by
  rw [← Clinear_apply,map_add,LinearMap.add_apply,Clinear_apply,Clinear_apply]

theorem C_add_right (x y z : Horiz G) : C G x (y+z) = C G x y + C G x z := by
  rw [← Clinear_apply,map_add,Clinear_apply,Clinear_apply]

theorem B_add_left (x y z : Horiz G) : B G (x+y) z = B G x z + B G y z := by
  rw [← Blinear_apply,map_add,LinearMap.add_apply,Blinear_apply,Blinear_apply]

theorem D_add_left (x y : Horiz G) (z : Middle G) :
    D G (x+y) z = D G x z + D G y z := by
  rw [← Dlinear_apply,map_add,LinearMap.add_apply,Dlinear_apply,Dlinear_apply]

theorem H_defect (x y z : Horiz G) :
    H G χ x y + H G χ (x+y) z - H G χ y z - H G χ x (y+z) =
      pairing χ (D G z (C G x y)) := by
  rw [associator,map_sub,map_add,map_add]
  unfold H
  abel

theorem active_cocycle (u h : Horiz G) {t : Horiz G} (ht : t ∈ kernel G χ) :
    H G χ (u+h) t - H G χ u t - H G χ (u+t) h + H G χ u h =
      A G χ h t - pairing χ (D G h (C G u t)) := by
  have h₁ := H_cocycle G χ u h ht
  have h₂ := H_defect G χ u t h
  rw [add_comm t h] at h₂
  unfold A
  linarith only [h₁,h₂]

theorem A_passive_right (h t : Horiz G) {v : Horiz G}
    (hv : v ∈ kernel G χ) :
    A G χ h (t+v) - A G χ h t - A G χ h v = -pairing χ (D G h (C G t v)) := by
  have h₁ := H_cocycle G χ h t hv
  have h₂ := H_cocycle G χ t h hv
  have h₃ := H_defect G χ t v h
  rw [add_comm t h] at h₂
  rw [add_comm v h] at h₃
  unfold A
  linarith only [h₁,h₂,h₃]

theorem A_passive_left (h h' : Horiz G) {z : Horiz G} (hz : z ∈ kernel G χ) :
    A G χ (h+h') z - A G χ h z - A G χ h' z =
      -pairing χ (D G h' (B G h z)) := by
  have h₁ := H_cocycle G χ h h' hz
  have h₂ := H_defect G χ z h h'
  have h₃ := H_defect G χ h z h'
  rw [add_comm z h] at h₂
  rw [add_comm z h'] at h₃
  rw [B,D_sub,map_sub]
  unfold A
  linarith only [h₁,h₂,h₃]

theorem R_add_right (h : Horiz G) {t v : Horiz G}
    (ht : t ∈ kernel G χ) (hv : v ∈ kernel G χ) :
    R G χ h (t+v) = R G χ h t + R G χ h v := by
  have h₁ := A_passive_right G χ h t hv
  have h₂ := jacobi_kernel G χ h ht hv
  rw [B,D_sub,map_sub] at h₂
  simp only [R,C_add_left,C_add_right,D_add,map_add]
  linarith only [h₁,h₂]

variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} {z : Horiz G}

theorem Radical.action_vanish (h : Radical G χ W T) (hz : z ∈ T) (u x : Horiz G) :
    pairing χ (D G x (B G u z)) = 0 := by
  have hi (j : Fin (count G 1)) : action G χ (axis j 1) (B G u z) = 0 := by
    have h₁ := h.vanish z hz _ (h.contains
      (LinearMap.mem_range_self (Mrat G χ) (Pi.single j 1))) u
    have he : realQ (Pi.single j 1) = axis j 1 := by
      ext i
      by_cases hij : i = j <;> simp [realQ,axis,hij]
    rw [Mrat_real,he,M_pair_real] at h₁
    rw [action_apply]
    exact h₁
  rw [← action_apply,← unit_expansion x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hi,
    smul_zero,Finset.sum_const_zero]

theorem R_add_left (h : Radical G χ W T) (hz : z ∈ T) (u v : Horiz G) :
    R G χ (u+v) z = R G χ u z + R G χ v z := by
  have he := A_passive_left G χ u v (h.passive hz)
  rw [Radical.action_vanish G χ h hz] at he
  simp only [R,D_add_left,map_add]
  linarith only [he]

theorem Radical.label_eq (h : Radical G χ W T) (hz : z ∈ T)
    {l₀ l : MidFreq G} (hl : coset G W l₀ l) (x : Horiz G) :
    pairing l (B G x z) = pairing l₀ (B G x z) := by
  have he := h.vanish _ hz (rat (l-l₀)) hl x
  simp only [realQ,rat,dotProduct,Pi.sub_apply,Int.cast_sub,Rat.cast_sub,Rat.cast_intCast,
    sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at he
  exact he

theorem Radical.shift_eq (h : Radical G χ W T) (hz : z ∈ T)
    {l₀ l : MidFreq G} (hl : coset G W l₀ l) (x : Horiz G) (n : Period G) :
    pairing (l + M G χ *ᵥ n) (B G x z) = pairing l₀ (B G x z) := by
  rw [pairing_add,M_pair,Radical.action_vanish G χ h hz,add_zero]
  exact Radical.label_eq G χ h hz hl x

#print axioms R_add_left
#print axioms R_add_right
#print axioms Radical.label_eq
end Cyclic.Sharp.Vertical
end
