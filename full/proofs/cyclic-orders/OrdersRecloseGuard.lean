import OrdersRecloseColumns

/-! A tube test of the enlarged list detects each
appended column using only a constant change of precision.
The operator norm controls all the columns simultaneously. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)
variable {d m p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (ω : Fin m → Vec d)
    {l : Vec (d+m) →ₗ[ℝ] ℝ} {ρ : ℝ}


lemma back_bound (i : Fin m) : ‖backAxis d i‖ ≤ 1 := by
  apply (Test.app_norm ..).trans
  rw [max_le_iff,norm_zero]
  refine ⟨zero_le_one,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
  intro j
  by_cases h : j=i <;> simp [axis,h]

lemma column_bound (hω : ∀ i, ‖ω i‖ ≤ 1) (hρ : 0 ≤ ρ)
    (hl : Tube (enlarged χ ω) ρ l) (i : Fin m) :
    ∃ a : ℤ, |l (insertTop m (ω i)) - a| ≤ ρ+ρ := by
  obtain ⟨hi,α,hα⟩ := hl
  obtain ⟨a,ha⟩ := hi _ (back_integer (d:=d) i)
  have h₁ := (hα (insertTop m (ω i))).trans
    (mul_le_of_le_one_right hρ ((bound_original _).trans (hω i)))
  have h₂ := (hα (backAxis d i)).trans (mul_le_of_le_one_right hρ (back_bound _))
  rw [enlarge_original] at h₁
  rw [enlarged,LinearMap.comp_apply,fold_back,ha] at h₂
  refine ⟨a,?_⟩
  rw [show l (insertTop m (ω i)) - (a:ℝ) = (l (insertTop m (ω i)) - α (χ (ω i))) - (a - α (χ (ω i))) by ring]
  exact (abs_sub ..).trans (add_le_add h₁ h₂)

theorem column_detect [NeZero p] {i : Fin m} {x : ZMod p}
    (hω : ∀ j, ‖ω j‖ ≤ 1)
    (hl : Tube (enlarged χ ω) (eps (n+4)) l)
    (hx : ZMod.toAddCircle x = (l (insertTop m (ω i)):UnitAddCircle)) :
    |center x| ≤ eps (n+3) := by
  obtain ⟨a,ha⟩ := column_bound χ ω hω (eps_pos _).le hl i
  have hb : eps (n+4) + eps (n+4) = eps (n+3) := by
    rw [eps,eps,pow_succ]
    field_simp
    ring
  rw [hb] at ha
  have hi : ((a:ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨a,by rw [zsmul_eq_mul,mul_one]⟩
  have he : ZMod.toAddCircle x = ((l (insertTop m (ω i)) - a : ℝ):UnitAddCircle) := by
    rw [AddCircle.coe_sub,hi,sub_zero,hx]
  rw [center_unique he (ha.trans_lt ((eps_le (by omega : 3 ≤ n+3)).trans_lt (by norm_num [eps])))]
  exact ha

#print axioms column_bound
#print axioms column_detect

end Cyclic.Orders.Joint.Reclose
end
