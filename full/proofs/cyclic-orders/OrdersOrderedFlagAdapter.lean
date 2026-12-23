import OrdersOrderedFlagDigits
import OrdersFlagBoxDefs
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

variable [NeZero p] {U : Fin m → ZMod p} {Z : ZMod p → Vec m}
  {y : X p r → Fin r → Vec m} {P : Form r m} {L : X p r → Vec m →ₗ[ℝ] ℝ}
  {E : X p r → Prop}

theorem Ordinary.base_integer (h : Ordinary n U Z y P L E) (x : ZMod p) :
    Nil.integral (Z x - CenterGuard.tuple U x) := by
  intro i
  obtain ⟨a,ha⟩ := h.char x i
  obtain ⟨b,hb⟩ := center_congruent (U i * x)
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,← ha,← hb,sub_sub_sub_cancel_right]
  rfl

theorem Ordinary.corrections (h : Ordinary n U Z y P L E) :
    ∃ T : Finset (Sharp.Z m), T.card ≤ 2^n ∧ (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^n) ∧
      ∀ h : X p r, ∀ i, ∃ v ∈ T, ∀ j, y h i j = Z (h i) j + (v j:ℝ) := by
  let g := fun z : X p r × Fin r => y z.1 z.2 - Z (z.1 z.2)
  let T := (Cube.values g).image Digit.floorZ
  have hg (x i j) : (Digit.floorZ (g (x,i)) j:ℝ) = g (x,i) j := by
    obtain ⟨a,ha⟩ := h.integer x i j
    change g (x,i) j = a at ha
    simp [Digit.floorZ,ha]
  refine ⟨T,card_image_le.trans h.card,?_,fun x i =>
    ⟨_,mem_image_of_mem _ (Cube.value_mem g (x,i)),fun j => ?_⟩⟩
  · intro v hv j
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    simp only [Cube.values,mem_image] at ha
    obtain ⟨⟨x,i⟩,_,rfl⟩ := ha
    have h' := (norm_le_pi_norm (g (x,i)) j).trans (h.bound x i)
    rw [Real.norm_eq_abs,← hg,← Int.cast_abs,← Int.natCast_natAbs] at h'
    exact_mod_cast h'
  · rw [hg]
    change _ = _ + (y x i j - Z (x i) j)
    abel

#print axioms Ordinary.corrections
end Cyclic.Orders.Flag
end
