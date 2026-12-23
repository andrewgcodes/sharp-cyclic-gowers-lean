import OrdersLayersNearFourDefs
import Mathlib.Algebra.Field.ZMod

/-! A uniformly translated random progression gives pairwise
independent samples before its length reaches the prime. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Finset Gowers.Glue
open scoped Classical BigOperators
set_option autoImplicit false
variable {p T : ℕ}

abbrev Seed (p : ℕ) := ZMod p × ZMod p
def site (z : Seed p) (l : Fin T) : ZMod p := z.1 + l.val*z.2

variable [Fact (Nat.Prime p)]

lemma pair_inj (ht : T ≤ p) (i j : Fin T) (hij : i ≠ j) :
    Function.Injective (fun z : Seed p => (site z i,site z j)) := by
  have hne : (i.val:ZMod p) ≠ j.val := by
    intro he
    apply hij
    apply Fin.ext
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (i.isLt.trans_le ht),
      ZMod.val_natCast_of_lt (j.isLt.trans_le ht)] at h
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp only [site,Prod.mk.injEq] at h
  have hyy : y = y' := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h.1 - h.2
  subst y'
  exact Prod.ext (add_right_cancel h.1) rfl

theorem pair_mean (ht : T ≤ p) (i j : Fin T) (hij : i ≠ j)
    (f : ZMod p → ℝ) (hf : (𝔼 x, f x) = 0) :
    (𝔼 z : Seed p, f (site z i)*f (site z j)) = 0 := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pair_inj ht i j hij))
  rw [Fintype.expect_equiv e (fun z => f (site z i)*f (site z j)) (fun z => f z.1 * f z.2) (fun _ => rfl),
    ← univ_product_univ,expect_product]
  simp only [← mul_expect,hf,mul_zero,Fintype.expect_const]

lemma variance [NeZero T] (ht : T ≤ p) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 4) :
    (𝔼 z : Seed p, ((𝔼 l : Fin T, f (site z l)) - 𝔼 x, f x)^2) ≤ 16/(T:ℝ) := by
  let g := fun x => f x - 𝔼 y, f y
  have h0 : (𝔼 x, g x) = 0 := by simp [g,expect_sub_distrib]
  have hb : energy g ≤ 16 := by
    unfold g
    rw [center_variance]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    refine expect_le univ_nonempty fun x _ => ?_
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hf x) 2).trans (by norm_num)
  have he (z : Seed p) :
      ((𝔼 l : Fin T, f (site z l)) - 𝔼 x, f x)^2 =
      (∑ i : Fin T, ∑ j : Fin T, g (site z i)*g (site z j)) / (T:ℝ)^2 := by
    have hh : (𝔼 l : Fin T, f (site z l)) - 𝔼 x, f x = 𝔼 l : Fin T, g (site z l) := by
      simp only [g,expect_sub_distrib,Fintype.expect_const]
    rw [hh,Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_pow,sq (∑ _ : Fin T, _),sum_mul_sum]
  simp only [he,← expect_div,expect_sum_comm]
  have hrow (i : Fin T) : (∑ j : Fin T, 𝔼 z : Seed p, g (site z i) * g (site z j)) ≤ 16 := by
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hji => pair_mean ht i j hji.symm g h0)]
    have hm (y : ZMod p) :
        (𝔼 x : ZMod p, g (site (x,y) i) * g (site (x,y) i)) = energy g := by
      unfold energy
      simp only [site,← sq]
      exact Fintype.expect_equiv (Equiv.addRight ((i.val : ZMod p)*y)) _ _ (fun _ => rfl)
    rw [← univ_product_univ,expect_product,expect_comm]
    simpa only [hm,Fintype.expect_const] using! hb
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hrow i)) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp

theorem chebyshev [NeZero T] (ht : T ≤ p) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 4)
    {δ : ℝ} (hδ : 0 < δ) :
    Cube.pr (fun z : Seed p => δ < |(𝔼 l : Fin T, f (site z l)) - 𝔼 x, f x|) ≤
      (16/(T:ℝ))/δ^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  refine le_trans ?_ (variance ht hf)
  rw [Gowers.pr_expect,expect_mul]
  apply expect_le_expect
  intro z _
  split
  next he =>
    rw [one_mul,← sq_abs ((𝔼 l : Fin T, f (site z l)) - 𝔼 x, f x)]
    exact pow_le_pow_left₀ hδ.le he.le 2
  rw [zero_mul]
  exact sq_nonneg _

#print axioms chebyshev
end Cyclic.Orders.NearFour.Sweep
end
