import OrdersBracketNearFourWidths

/-! The long integral coordinates are read by a fixed linear operation,
so every joint defect is the image of one joint defect of Y. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {K : ℕ} {Y : ZMod p → Vec r} {b : Fin r → Vec r}

def mask (b : Fin r → Vec r) (K : ℕ) (D : Vec r →ₗ[ℝ] Vec r) : Vec r →ₗ[ℝ] Vec r where
  toFun x i := if ‖b i‖ ≤ radius K then D x i else 0
  map_add' x y := by
    funext i
    by_cases h : ‖b i‖ ≤ radius K <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : ‖b i‖ ≤ radius K <;> simp [h]

lemma mask_apply (b : Fin r → Vec r) (K : ℕ) (D : Vec r →ₗ[ℝ] Vec r) (x : Vec r)
    (i : Fin r) : mask b K D x i = if ‖b i‖ ≤ radius K then D x i else 0 := rfl

lemma post_card {X U V : Type} [Fintype X] (f : X → U) (g : X → V) (u : U → V)
    (he : ∀ x, g x = u (f x)) : (Cube.values g).card ≤ (Cube.values f).card := by
  have hs : Cube.values g ⊆ (Cube.values f).image u := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_image_of_mem _ ht,(he t).symm⟩
  exact (card_le_card hs).trans card_image_le

lemma regular_digits [NeZero p] {T : ZMod p → Coeff r} (hY : Regular n Y)
    (f : Vec r →ₗ[ℝ] Vec r) (hT : ∀ x i, (T x i:ℝ) = f (Y x) i) : Regular n T := by
  let u := fun x : Vec r => fun i => ⌊f x i⌋
  have he (x : ZMod p × ZMod p) : defect T x = u (defect Y x) := by
    funext i
    have hi : f (defect Y x) i = (defect T x i:ℝ) := by
      simp only [defect,map_add,map_sub,Pi.add_apply,Pi.sub_apply,Int.cast_add,
        Int.cast_sub,hT]
    exact (congrArg Int.floor hi |>.trans (Int.floor_intCast _)).symm
  exact (post_card _ _ u he).trans hY

lemma dual_bound (hY : Lifts n Y) {D : Vec r →ₗ[ℝ] Vec r}
    (hb : ∀ i x, |D x i| * ‖b i‖ ≤ (2:ℝ)^(3*r)*‖x‖)
    (i : Fin r) (x : ZMod p) :
    |D (Y x) i| * ‖b i‖ ≤ (2^n:ℝ)^4 := by
  apply (hb i (Y x)).trans
  have hn : ‖Y x‖ ≤ (2:ℝ)^n :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun t => by rw [Real.norm_eq_abs]; exact hY.bound _ t)
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by have := hY.size; omega)

variable [NeZero p]

theorem digits (hY : Lifts n Y) (hK : 2 ≤ K) (hk : K = 2^n)
    {D : Vec r →ₗ[ℝ] Vec r}
    (hd : ∀ x i, ∃ m : ℤ, D (Y x) i = m)
    (he : ∀ x, x = ∑ i, D x i • b i) (hp : ∀ i, 0 < ‖b i‖)
    (hb : ∀ i x, |D x i| * ‖b i‖ ≤ (2:ℝ)^(3*r) * ‖x‖) :
    ∃ T δ : ZMod p → Coeff r, (∀ x i, |T x i| ≤ ((K^9:ℕ):ℤ)) ∧ Regular n T ∧
      (∀ x i, (δ x i:ℝ) = mask b K D (Y x) i) ∧
      (∀ x i, |δ x i| ≤ ((K^10 * stride K ‖b i‖:ℕ):ℤ)) ∧
      ∀ x, Y x = combine b (T x) + ∑ i, δ x i • col K (b i) := by
  choose m hm using hd
  let δ := fun x i => if ‖b i‖ ≤ radius K then m x i else 0
  let T := fun x i => if ‖b i‖ ≤ radius K then 0 else m x i
  have hu (x : ZMod p) (i : Fin r) : |(m x i:ℝ)| * ‖b i‖ ≤ (K:ℝ)^4 := by
    rw [← hm,hk,Nat.cast_pow,Nat.cast_ofNat]
    exact dual_bound hY hb i x
  refine ⟨T,δ,?_,regular_digits hY.regular (D - mask b K D) ?_,?_,?_,?_⟩
  · intro x i
    unfold T
    split
    · simp
    · next h => exact long_bound hK (lt_of_not_ge h) (hu x i)
  · intro x i
    by_cases h : ‖b i‖ ≤ radius K <;> simp [T,mask_apply,h,hm]
  · intro x i
    by_cases h : ‖b i‖ ≤ radius K <;> simp [δ,mask_apply,h,hm]
  · intro x i
    unfold δ
    split
    · next h => exact short_bound hK (hp i) h (hu x i)
    · simp only [abs_zero]; positivity
  intro x
  conv_lhs => rw [he (Y x)]
  rw [combine_apply,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hm]
  by_cases h : ‖b i‖ ≤ radius K <;>
    simp only [T,δ,col,h,↓reduceIte,zero_smul,zero_add,add_zero,Int.cast_smul_eq_zsmul]

#print axioms regular_digits
#print axioms dual_bound
#print axioms digits
end ShortGrid
end Cyclic.Orders.NearFour
end
