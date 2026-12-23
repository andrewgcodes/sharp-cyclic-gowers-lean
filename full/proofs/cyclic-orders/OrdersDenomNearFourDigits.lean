import OrdersDenomNearFourRank
import U3DenomCarries
import NetworkDilationAtoms

/-! Digitize after a common shift. Subtract the digits of zero to avoid
an extra constant column. For a joint defect, compare the two pair sums
using the same carry decoder. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset U3.Denom
open scoped Classical Pointwise
set_option autoImplicit false
variable {r n A : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

def weight (n w i : ℕ) : ℕ := if w = 0 then 0 else (2^n)^i

lemma weight_bound (n w : ℕ) (hn : 2 ≤ n) (i : Fin (places n (3*w))) :
    weight n (3*w) i.val ≤ 2^(2*n)*w := by
  by_cases hw : w = 0
  · simp [weight,hw]
  rw [weight,if_neg (by omega)]
  have ht : i.val ≤ Nat.log (2^n) (1+3*w)+1 := Nat.le_of_lt_succ i.isLt
  refine (Nat.pow_le_pow_right (by positivity) ht).trans ?_
  rw [pow_succ,two_mul,pow_add,mul_right_comm]
  have hb : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact Nat.mul_le_mul_right _ ((Nat.pow_log_le_self _ (by omega : 1+3*w ≠ 0)).trans
    (le_trans (by omega : 1+3*w ≤ 4*w) (Nat.mul_le_mul_right w hb)))

def column (n : ℕ) (W : Fin r → ℕ) (j : Fin (dim n W)) : Z r :=
  let t := position n W j
  Pi.single t.1 (weight n (W t.1) t.2.val : ℤ)

lemma digit_value (hn : 2 ≤ n) (W : Fin r → ℕ) (z : Z r)
    (hz : ∀ i, (z i).natAbs ≤ W i) :
    ∑ j, digits n 1 W z j • column n W j =
      ∑ i, (z i + (W i:ℤ)) • unit i := by
  let F := fun t : Pos n W =>
    digit (2^n) t.2.val (shifted 1 (W t.1) (z t.1) / 1) •
      (Pi.single t.1 (weight n (W t.1) t.2.val : ℤ) : Z r)
  apply (sum_position n W F).trans
  apply sum_congr rfl
  intro i _
  have hx : (z i).natAbs ≤ 1*W i := by simpa using hz i
  by_cases hw : W i = 0
  · have he : z i = 0 := by omega
    simp [F,weight,hw,he]
  have he := digits_sum (shifted_lt (by decide : 0 < 1) hn hx)
  have hh : (↑(shifted 1 (W i) (z i) / 1) : ℤ) = z i + (W i:ℤ) := by
    rw [Nat.div_one,shifted_cast hx,Nat.cast_one,one_mul]
  rw [← hh,← he,sum_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,mul_smul]
  dsimp only [F]
  congr 1
  ext a
  by_cases ha : a = i <;> simp [weight,hw,unit,ha]

def code (n : ℕ) (W : Fin r → ℕ) (v : Z r) :=
  digits n 1 W v - digits n 1 W 0

lemma code_value (hn : 2 ≤ n) (W : Fin r → ℕ) (z : Z r)
    (hz : ∀ i, (z i).natAbs ≤ W i) : z = ∑ j, code n W z j • column n W j := by
  simp only [code,Pi.sub_apply,sub_smul,sum_sub_distrib,digit_value hn W z hz,
    digit_value hn W 0 (by simp),Pi.zero_apply,zero_add,add_smul,sum_add_distrib,
    add_sub_cancel_right,decompose]

lemma code_regular (n a : ℕ) (W : Fin r → ℕ) {f : H → Z r}
    (hf : ∀ x i, (f x i).natAbs ≤ 1*W i)
    (hd : ∀ x i, (defect f x i).natAbs ≤ 1*W i) (hreg : Regular a f) :
    Regular (a+4*dim n W) (fun x => code n W (f x)) := by
  let g := code n W
  let R := Cube.values (fun h : Fin (dim n W) → Bool × Bool =>
    fun i => correction (2^n) (h i))
  have hr : R.card ≤ 2^(2*dim n W) := by
    unfold R
    rw [Network.Dilation.values_image]
    refine card_image_le.trans_eq ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,pow_mul]
    rfl
  have hs : Cube.values (defect (fun x => g (f x))) ⊆
      (Cube.values (defect f)).image g + (R-R) := by
    intro v hv
    obtain ⟨⟨x,y⟩,rfl⟩ := Network.Dilation.exists_value hv
    let w := defect f (x,y)
    obtain ⟨u,hu⟩ := pair_digits n W (hf x) (hf y)
    obtain ⟨v,hv⟩ := pair_digits n W (hf (x+y)) (hd (x,y))
    have hw : f (x+y) + defect f (x,y) = f x + f y := by dsimp [defect]; abel
    rw [hw] at hv
    refine mem_add.mpr ⟨g w,mem_image_of_mem _ (Cube.value_mem _ (x,y)),
      (fun i => correction (2^n) (u i)) - fun i => correction (2^n) (v i),
      sub_mem_sub (Cube.value_mem _ u) (Cube.value_mem _ v),?_⟩
    ext i
    have h₁ := congrFun hu i
    have h₂ := congrFun hv i
    simp only [Pi.add_apply,decode] at h₁ h₂
    simp only [w,g,code,defect,Pi.add_apply,Pi.sub_apply]
    simp only [defect] at h₂
    linarith only [h₁,h₂]
  refine (card_le_card hs).trans (card_add_le.trans ?_)
  refine (Nat.mul_le_mul (card_image_le.trans hreg) (card_sub_le.trans
    (Nat.mul_le_mul hr hr))).trans_eq ?_
  rw [← pow_add,← pow_add]
  congr 1
  omega

#print axioms code_regular
end Cyclic.Orders.NearFour.Anchor
end
