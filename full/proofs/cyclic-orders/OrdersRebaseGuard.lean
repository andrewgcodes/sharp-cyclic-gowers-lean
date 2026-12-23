import OrdersRebaseActive

/-! Large displacements use only the disk bound. If
both tapers vanish, no branch decision is required. Thus
one guard covers the entire transformed signal. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {z : Vec (r+(b+1))} {δ : ℝ}
variable {θ η : ℝ} {lam₀ lam₁ : ℂ}
open Shear (PairGuard)
variable {S : Fin s → Vec b} {a' x' y' : Vec s} {z' : Vec (s+(b+1))}


theorem augmented_guard (hb : b ≤ 2) (hB : 1 ≤ B) (ht : Taper u v θ η)
    (hg : PairGuard B x y x' y' lam₀ lam₁) (R : Fin r → Vec b) (S : Fin s → Vec b)
    (a : Vec r) (a' : Vec s) (c : Vec b) :
    PairGuard (32*B) (augment R a c x u) (augment R a c y v)
      (augment S a' c x' u) (augment S a' c y' v) ((θ:ℂ)*lam₀) ((η:ℂ)*lam₁) := by
  have h₀ := taper_bound ht.left hg.1
  have h₁ := taper_bound ht.right hg.2.1
  refine ⟨h₀,h₁,?_⟩
  intro z z' h h'
  let ρ := max ‖z‖ ‖z'‖
  have hl : ‖z‖ ≤ ρ := le_max_left _ _
  have hr : ‖z'‖ ≤ ρ := le_max_right _ _
  by_cases hd : 1/8 ≤ ρ
  · have hu := large_rate hB hd
    exact ⟨(norm_sub_le _ _).trans ((show ‖(η:ℂ)*lam₁‖ + ‖(θ:ℂ)*lam₀‖ ≤ 2 by linarith).trans hu),
      Or.inr (h₀.trans ((by norm_num : (1:ℝ) ≤ 2).trans hu))⟩
  by_cases hp : 0 < θ ∨ 0 < η
  · exact active hb hB ht hg h h' hl hr (lt_of_not_ge hd) hp
  have hp := not_or.mp hp
  have hθ₀ := le_of_not_gt hp.1
  have hη₀ := le_of_not_gt hp.2
  have hθ := le_antisymm hθ₀ ht.left.1
  have hη := le_antisymm hη₀ ht.right.1
  have hn : 0 ≤ 32*B*ρ := by
    have := zero_le_one.trans hB
    have := (norm_nonneg z).trans hl
    positivity
  simp only [hθ,hη,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
  exact ⟨hn,Or.inr hn⟩

#print axioms augmented_guard

end Cyclic.Orders.Joint.Rebase
end
