import OrdersDriftAverage

/-! A homomorphism taking only uniformly short values vanishes,
so different choices of presentations give the same answer. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
variable {X : Type} [AddCommGroup X] [Fintype X]

theorem vanishes (hg : Gap U W R) (hD : 3*D ≤ R) (P : X →+ Space U W)
    (h : ∀ x, Close (step U W) D (P x)) : P = 0 := by
  unfold Close at h
  choose z hz hh using h
  have hd (x y) : z x + z y - z (x+y) ∈ W := by
    apply near_zero hg
    · exact (norm_sub_le _ _).trans (by linarith [norm_add_le (z x) (z y),hz x,hz y,hz (x+y)])
    rw [map_sub,map_add,hh,hh,hh,map_add,sub_self]
  ext x
  have e : (∑ y, z (x+y)) = ∑ y, z y := Equiv.sum_comp (Equiv.addLeft x) z
  have hw := W.smul_mem (Fintype.card X:ℝ)⁻¹ (W.sum_mem (t:=univ) fun y _ => hd x y)
  rw [sum_sub_distrib,sum_add_distrib,e,add_sub_cancel_right,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)] at hw
  exact (hh x).symm.trans (step_zero hg hw)

theorem unique (hg : Gap U W R) (hD : 6*D ≤ R)
    (g : X → Space U W) {P Q : X →+ Space U W}
    (hp : ∀ x, Close (step U W) D (g x-P x))
    (hq : ∀ x, Close (step U W) D (g x-Q x)) : P = Q := by
  apply sub_eq_zero.mp
  apply vanishes hg (D:=D+D) (by linarith)
  intro x
  have H := (hq x).add (hp x).neg
  rw [show g x-Q x + -(g x-P x) = P x-Q x by abel] at H
  exact H

#print axioms vanishes
#print axioms unique
end Cyclic.Orders.Joint.Drift
end
