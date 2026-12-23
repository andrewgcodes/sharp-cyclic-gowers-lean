import OrdersShearEndpoint

/-! Telescope the product over slots on a bounded input
box. The variation of any monomial is bounded in terms
of the box radius and the number of slots. -/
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
variable {L : ℝ}


lemma product_variation (S : Finset (Fin k)) (f g : Fin k → ℝ)
    (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (he : ∀ i, |f i-g i| ≤ L) :
    |(∏ i ∈ S, f i) - (∏ i ∈ S, g i)| ≤ S.card * B^S.card * L := by
  have hb := zero_le_one.trans hB
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ht : |∏ j ∈ S, g j| ≤ B^S.card := by
      rw [Finset.abs_prod]
      refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hg j)).trans_eq ?_
      rw [prod_const]
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,pow_succ]
    have h (a b : ℝ) : f i * a - g i * b = f i * (a-b) + (f i-g i)*b := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) hb)
      (mul_le_mul (he i) ht (abs_nonneg _) hL)).trans ?_
    have hc : L*B^S.card ≤ L*B^S.card*B :=
      le_mul_of_one_le_right (by positivity) hB
    linarith only [hc]

lemma monomial_variation (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (a : Address k r) :
    |entry y a (origin k r) - entry x a (origin k r)| ≤ k*B^k * ‖y-x‖ := by
  have he (i : Fin k) : |piece (y i) (a i) none - piece (x i) (a i) none| ≤ ‖y-x‖ := by
    cases a i with
    | none => simpa only [piece,sub_self,abs_zero] using norm_nonneg (y-x)
    | some j =>
      exact (Nil.abs_coord_le ((y-x) i) j).trans (norm_le_pi_norm (y-x) i)
  simpa only [entry,origin,card_univ,Fintype.card_fin] using
    product_variation univ (fun i => piece (y i) (a i) none) (fun i => piece (x i) (a i) none)
      hB (norm_nonneg _) (fun i => piece_bound hB ((norm_le_pi_norm y i).trans hy) _)
      (fun i => piece_bound hB ((norm_le_pi_norm x i).trans hx) _) he

#print axioms product_variation
#print axioms monomial_variation

end Cyclic.Orders.Joint.Shear
end
