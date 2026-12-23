import OrdersDenomMixedDefs
import SharpShortCharacters
import GowersOrthogonality

/-! The character product on a d-cube is a single character with
the alternating sum as frequency. Its average over the test torus
can only see internal cubes with exact rational cancellation. -/

noncomputable section
namespace Cyclic.Orders.Mixed
open Sharp MeasureTheory UnitAddTorus Finset
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] {d t : ℕ}

def gate (P : Prop) (k : Z t) (z : Torus t) := if P then conj (mFourier k z) else 0

lemma twist_char (n : ℕ) (k : Z t) (z : Torus t) :
    Gowers.twist n (mFourier k z) = mFourier (((-1:ℤ)^n) • k) z := by
  induction n with
  | zero => simp [Gowers.twist]
  | succ n ih => rw [Gowers.twist_succ,ih,pow_succ,mul_neg_one,neg_smul,mFourier_neg]

lemma prod_char {ι : Type} (s : Finset ι) (a : ι → Z t) (z : Torus t) :
    ∏ i ∈ s, mFourier (a i) z = mFourier (∑ i ∈ s, a i) z := by
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,mFourier_add,ih]

lemma rat_alt (a : Word d → Z t) :
    alt (fun w => rat (a w)) = 0 ↔ alt a = 0 := by
  let f : Z t →+ VecQ t :=
    { toFun := rat
      map_zero' := by ext; simp [rat]
      map_add' := by intros; ext; simp [rat] }
  have hi : Function.Injective f := by
    intro x y h
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun h i)
  have he : f (alt a) = alt (fun w => rat (a w)) := by
    unfold alt
    rw [map_sum]
    exact sum_congr rfl fun _ _ => map_zsmul f _ _
  rw [← he,← map_zero f,hi.eq_iff]

def corner (f : H → ℂ) (u : Params d H) : ℂ := Gowers.cube (fun _ => f) u.1 u.2

lemma corner_bound {ψ : H → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1) (u : Params d H) :
    ‖corner ψ u‖ ≤ 1 := by
  rw [corner,Gowers.cube,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => by rw [Gowers.norm_twist]; exact hψ _)

lemma corner_mul (f g : H → ℂ) (u : Params d H) :
    corner (fun x => f x * g x) u = corner f u * corner g u := by
  simp only [corner,Gowers.cube,Gowers.twist_mul,prod_mul_distrib]

lemma gate_corner (E : H → Prop) (γ : H → Z t) (u : Params d H) (z : Torus t) :
    corner (fun x => gate (E x) (γ x) z) u =
      gate (inside E u) (alt (fun w => γ (slot w u))) z := by
  change (∏ w : Word d, Gowers.twist w.card (gate (E (slot w u)) (γ (slot w u)) z)) = _
  by_cases h : inside E u
  · simp only [gate,show ∀ w, E (slot w u) from h,h,if_true,Gowers.twist_conj,twist_char,
      ← map_prod,alt]
    exact congrArg conj (prod_char _ _ _)
  · have hn := h
    unfold inside at hn
    obtain ⟨w,hw⟩ := not_forall.mp hn
    rw [prod_eq_zero (mem_univ w) (by simp [gate,hw]),gate,if_neg h]

lemma power [Fintype H] (hd : 0 < d) (f : H → ℂ) :
    Gowers.U d f ^ (2^d) = 𝔼 u : Params d H, (corner f u).re := by
  suffices he : (↑(Gowers.U d f ^ (2^d)) : ℂ) = 𝔼 u : Params d H, corner f u by
    simpa only [Complex.ofReal_re,Complex.re_expect] using congrArg Complex.re he
  rw [Gowers.U_pow hd,Gowers.mixed,Gowers.expect_prod]
  rfl

def summand (E : H → Prop) (γ : H → Z t) (ψ : H → ℂ) (u : Params d H) (z : Torus t) :=
  corner ψ u * gate (inside E u) (alt (fun w => γ (slot w u))) z

lemma summand_continuous (E : H → Prop) (γ : H → Z t) (ψ : H → ℂ) (u : Params d H) :
    Continuous (summand E γ ψ u) := by
  unfold summand gate
  split
  · exact continuous_const.mul (Complex.continuous_conj.comp (mFourier _).continuous)
  · exact continuous_const

lemma summand_bound (E : H → Prop) (γ : H → Z t) {ψ : H → ℂ}
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) (u : Params d H) :
    (∫ z, (summand E γ ψ u z).re ∂haar t) ≤
      if exactCube E (rat ∘ γ) u then (1:ℝ) else 0 := by
  have hi := (summand_continuous E γ ψ u).integrable_of_hasCompactSupport
    (μ := haar t) (HasCompactSupport.of_compactSpace _)
  refine (integral_re hi).le.trans ?_
  simp only [summand,gate,exactCube,Function.comp_apply,rat_alt]
  by_cases h : inside E u
  · simp only [h,if_true,true_and,integral_const_mul,integral_conj,torus_integral_char]
    split
    · simp only [map_one,mul_one]
      exact (Complex.re_le_norm _).trans (corner_bound hψ _)
    · simp
  · simp [h]

#print axioms gate_corner
#print axioms power
#print axioms summand_bound
end Cyclic.Orders.Mixed
end
