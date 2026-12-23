import OrdersShearPairMetric

/-! In a repeated tuple every pair of slots supplies a
valid displacement to the common guard. Unless the starting
weight is already small, all such pairs coincide literally. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
variable {l s : ℕ} {Q : Coefficients l s} {x' y' : Shifts l s} {M : ℝ}


def PairGuard (B : ℝ) (X Y : Vec r) (U V : Vec s) (a b : ℂ) : Prop :=
  ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ∀ z w, Nil.integral (Y-X-z) → Nil.integral (V-U-w) →
    ‖b-a‖ ≤ B*max ‖z‖ ‖w‖ ∧ ((Y-X = z ∧ V-U = w) ∨ ‖a‖ ≤ B*max ‖z‖ ‖w‖)

theorem pair_repeat (hk : 1 ≤ k) (hl : 1 ≤ l) (hB : 1 ≤ B)
    {X Y : Vec r} {U V : Vec s} (h : PairGuard B X Y U V a b) :
    JointGuard B (repeatInput k X) (repeatInput k Y) (repeatInput l U) (repeatInput l V)
      a b := by
  obtain ⟨ha,hb,hg⟩ := h
  refine ⟨ha,hb,?_⟩
  intro z w hz hw
  let i₀ : Fin k := ⟨0,hk⟩
  let j₀ : Fin l := ⟨0,hl⟩
  have ht (i : Fin k) (j : Fin l) :
      ‖b-a‖ ≤ B*max ‖z‖ ‖w‖ ∧
        ((Y-X = z i ∧ V-U = w j) ∨ ‖a‖ ≤ B*max ‖z‖ ‖w‖) := by
    obtain ⟨hu,hv⟩ := hg (z i) (w j) (hz i) (hw j)
    have hle := mul_le_mul_of_nonneg_left
      (max_le_max (norm_le_pi_norm z i) (norm_le_pi_norm w j)) (zero_le_one.trans hB)
    exact ⟨hu.trans hle,hv.imp_right (fun he => he.trans hle)⟩
  refine ⟨(ht i₀ j₀).1,?_⟩
  by_cases hsmall : ‖a‖ ≤ B*max ‖z‖ ‖w‖
  · exact Or.inr hsmall
  exact Or.inl ⟨funext fun i => ((ht i j₀).2.resolve_right hsmall).1,
    funext fun j => ((ht i₀ j).2.resolve_right hsmall).2⟩

#print axioms pair_repeat

end Cyclic.Orders.Joint.Shear
end
