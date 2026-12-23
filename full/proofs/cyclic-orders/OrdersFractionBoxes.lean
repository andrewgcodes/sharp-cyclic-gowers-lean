import OrdersFractionPositions

/-! Count simultaneous integer vectors using the
product of their actual widths. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


def box (W : Fin m → ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun i => Icc (-(W i:ℤ)) (W i:ℤ)

lemma in_box {W : Fin m → ℕ} {z : Fin m → ℤ} (hw : ∀ i, (z i).natAbs ≤ W i) :
    z ∈ box W := by
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp ?_)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hw i

lemma box_card {W : Fin m → ℕ} (hw : ∏ i, (1+W i) ≤ 2^B) :
    (box W).card ≤ 2^(m+B) := by
  rw [box,Fintype.card_piFinset]
  have hc (i) : (Icc (-(W i:ℤ)) (W i:ℤ)).card ≤ 2*(1+W i) := by
    rw [Int.card_Icc]
    omega
  refine (prod_le_prod' (s:=univ) (fun i _ => hc i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_left _ hw

lemma product_subfamily (a : Fin m → Fin l) (hi : Function.Injective a)
    (W : Fin l → ℕ) : (∏ i, (2 + W (a i))) ≤ ∏ j, (2 + W j) := by
  have he : (∏ i, (2 + W (a i))) = ∏ j ∈ univ.image a, (2 + W j) := by
    rw [prod_image hi.injOn]
  rw [he]
  exact prod_le_prod_of_subset_of_one_le (subset_univ _) (fun _ _ => Nat.zero_le _)
    (fun _ _ _ => by omega)

#print axioms box_card
#print axioms product_subfamily

end Cyclic.Orders.Joint.Fraction
end
