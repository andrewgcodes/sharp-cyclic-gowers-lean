import OrdersRebaseWindow

/-! If the cutoff is positive at either end, a short
motion on the torus agrees with the motion of the actual
centered lifts. The cutoff stays Lipschitz across the cut. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}


theorem window_literal (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2)
    {d : Vec b} (hi : integral (v-u-d)) (hd : ‖d‖ < 1/8)
    (hp : 0 < window u ∨ 0 < window v) : v-u = d := by
  apply sub_eq_zero.mp
  apply Nil.integral_small hi
  apply (norm_sub_le _ _).trans_lt
  have hh := norm_sub_le v u
  rcases hp with h|h <;> linarith [window_open h]

theorem window_taper (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    Taper u v (window u) (window v) := by
  refine ⟨window_range u,window_range v,?_,fun _ hi hd hp => window_literal hu hv hi hd hp⟩
  intro d hi
  obtain ⟨hu₀,hu₁⟩ := window_range u
  obtain ⟨hv₀,hv₁⟩ := window_range v
  by_cases hd : 1/8 ≤ ‖d‖
  · rw [abs_le]
    constructor <;> linarith
  by_cases hp : 0 < window u ∨ 0 < window v
  · rw [← window_literal hu hv hi (lt_of_not_ge hd) hp]
    exact window_lip _ _
  obtain ⟨h₁,h₂⟩ := not_or.mp hp
  rw [le_antisymm (le_of_not_gt h₁) hu₀,le_antisymm (le_of_not_gt h₂) hv₀,sub_zero,abs_zero]
  positivity

#print axioms window_literal
#print axioms window_taper

end Cyclic.Orders.Joint.Rebase
end
