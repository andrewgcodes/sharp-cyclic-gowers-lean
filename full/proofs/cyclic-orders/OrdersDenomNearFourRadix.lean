import OrdersDenomNearFourDigits

/-! A linear number of bounded digits with jointly bounded defect alphabet. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset U3.Denom
open scoped Classical Pointwise
set_option autoImplicit false
variable {r n A : ℕ}

lemma enlarge_widths (hn : 2 ≤ n) (hr : r ≤ A*n) {W : Fin r → ℕ}
    (hw : (∏ i, (1+W i)) ≤ 2^(A*n^2)) :
    (∏ i, (1+3*W i)) ≤ 2^(2*A*n^2) := by
  have h (i : Fin r) (_ : i ∈ univ) : 1+3*W i ≤ 2^2*(1+W i) := by omega
  refine (prod_le_prod' h).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left (A*n) hn]

theorem radix : AnchorDigits := by
  intro A hA
  refine ⟨25*A,by omega,?_⟩
  intro n hn H _ _ r hr W f hw hf hreg
  let W' := fun i => 3*W i
  have hW := enlarge_widths hn hr hw
  have hs : dim n W' ≤ 3*(2*A*n) :=
    dim_le hn (hr.trans (Nat.mul_le_mul_right _ (by omega))) W' hW
  let index := fun j => (position n W' j).1
  let a := fun j => weight n (W' (index j)) (position n W' j).2.val
  have hbig : 2*n ≤ 25*A*n := Nat.mul_le_mul_right _ (by omega)
  have hv (x i) : (f x i).natAbs ≤ 1*W' i :=
    (hf x i).trans (by unfold W'; omega)
  have hd (x i) : (defect f x i).natAbs ≤ 1*W' i := by
    dsimp only [defect,Pi.add_apply,Pi.sub_apply]
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf _ i) (hf _ i))) (hf _ i)).trans ?_)
    unfold W'
    omega
  refine ⟨dim n W',index,a,fun x => code n W' (f x),?_,?_,?_,?_,?_⟩
  · rw [Nat.mul_assoc] at hs ⊢
    omega
  · intro j
    exact (weight_bound n (W (index j)) hn (position n W' j).2).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbig))
  · intro x j
    dsimp only [code,Pi.sub_apply]
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
      (digits_bound n 1 W' _ _) (digits_bound n 1 W' _ _)).trans ?_)
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hle : A*n + 4 * dim n W' ≤ 25*A*n := by
      rw [Nat.mul_assoc] at hs ⊢
      omega
    exact (show (Cube.values (defect (fun x => code n W' (f x)))).card ≤ _ from
      code_regular n (A*n) W' hv hd hreg).trans (Nat.pow_le_pow_right (by decide) hle)
  · intro x
    exact code_value hn W' (f x) (by simpa only [one_mul] using hv x)

#print axioms radix
end Cyclic.Orders.NearFour.Anchor
end
