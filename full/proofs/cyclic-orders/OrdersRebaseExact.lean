import OrdersRebaseDisplacement

/-! All coordinates of an augmented step are determined
by its first part, its clocks and its last coordinate. When
the old step and clock step are literal, the new step is too. -/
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


lemma parts_ext {z w : Vec (r+(b+1))}
    (hf : firstPart r b z = firstPart r b w)
    (hc : clockPart r b z = clockPart r b w)
    (hl : lastPart r b z = lastPart r b w) : z = w := by
  funext i
  cases i using Fin.addCases with
  | left j => exact congrFun hf j
  | right j =>
    cases j using Fin.addCases with
    | left i => exact congrFun hc i
    | right i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hl

theorem Admissible.exact_step (h : Admissible R a c x y u v z) (hz : ‖z‖ < 1)
    (hc : v-u = clockPart r b z) (he : y-x = undoStep R z) :
    augment R a c y v - augment R a c x u = z := by
  apply parts_ext (r:=r) (b:=b)
  · rw [map_sub,first_augment,first_augment]
    rw [undoStep,← hc,map_sub] at he
    unfold adjusted
    exact sub_eq_zero.mp (by
      have hh := sub_eq_zero.mpr he
      convert hh using 1
      abel)
  · rw [map_sub,clock_augment,clock_augment,← hc]
    abel
  rw [map_sub,last_augment,last_augment,sub_self,h.last hz]

structure Taper (u v : Vec b) (θ η : ℝ) : Prop where
  left : θ ∈ Set.Icc (0:ℝ) 1
  right : η ∈ Set.Icc (0:ℝ) 1
  lip : ∀ d, integral (v-u-d) → |η-θ| ≤ 8*‖d‖
  literal : ∀ d, integral (v-u-d) → ‖d‖ < 1/8 → 0 < θ ∨ 0 < η → v-u = d

lemma Admissible.literal (h : Admissible R a c x y u v z) (ht : Taper u v θ η)
    (hz : ‖z‖ < 1/8) (hp : 0 < θ ∨ 0 < η) :
    v-u = clockPart r b z :=
  ht.literal _ h.clock ((clock_norm z).trans_lt hz) hp

#print axioms parts_ext
#print axioms Admissible.exact_step
#print axioms Admissible.literal

end Cyclic.Orders.Joint.Rebase
end
