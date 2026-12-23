import OrdersClockAggregate

/-! Bounded-length field relations on the directions become
literal relations on homomorphisms by the gap. No real error
is multiplied by an arbitrary field coefficient. -/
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
open Menu (eval Walk)
variable {p k : ℕ} [Fact (Nat.Prime p)] {J : Type} [Fintype J]

lemma close_sum (v : J → Space U W) (h : ∀ j, Close (step U W) D (v j)) :
    Close (step U W) (Fintype.card J * D) (∑ j, v j) := by
  unfold Close at h
  choose z hz he using h
  refine ⟨∑ j, z j,?_,by rw [map_sum];exact sum_congr rfl fun j _ => he j⟩
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hz j)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

def linear (P : J → ZMod p →+ Space U W) (a : J → ZMod p) : ZMod p →+ Space U W :=
  AddMonoidHom.mk' (fun t => ∑ j, P j (a j*t)) (by
    intro t v
    simp only [mul_add,map_add,sum_add_distrib])

theorem linear_vanish (hg : Gap U W R)
    (hR : 3*(2^n+Fintype.card J*(2:ℝ)^n) ≤ R)
    (S : J → ZMod p → Prop) (g : J → ZMod p → ℝ) (P : J → ZMod p →+ Space U W)
    (a : J → ZMod p)
    (hc : ∀ j t, ∃ v : Walk (S j) k t,
      Close (step U W) (2^n) (real U W (eval (g j) v.coeff)-P j t))
    (h : ∀ t : ZMod p, ∀ v : ∀ j, Walk (S j) k (a j*t),
      IBox n U (∑ j, eval (g j) (v j).coeff)) :
    linear P a = 0 := by
  apply vanishes hg hR
  intro t
  choose v hv using fun j => hc j (a j*t)
  have hs := close_sum _ hv
  have hb := box_close (h t v) W
  rw [map_sum] at hb
  rw [sum_sub_distrib] at hs
  have hh := hb.add hs.neg
  rw [← sub_eq_add_neg,sub_sub_cancel] at hh
  exact hh

#print axioms linear_vanish
end Cyclic.Orders.Joint.Drift
end
