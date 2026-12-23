import U3PartnersSpectrum

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

open Cyclic.Gowers (chi_sub chi_add chi_expect)
def proj (E S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  ∑ i ∈ S, conj (chi i x) * conj (coef E i)

lemma proj_ip (E S : Finset (ZMod p)) :
    (𝔼 x, (ind E x : ℂ) * proj E S x) = (weight E S : ℂ) := by
  simp only [proj,mul_sum,← mul_assoc,expect_sum_comm,← expect_mul,
    weight,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change coef E i * conj (coef E i) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

def pair (E : Finset (ZMod p)) (u : ZMod p × ZMod p) : ℂ := coef E u.1 * coef E u.2

lemma proj_sq (E S : Finset (ZMod p)) (x : ZMod p) :
    proj E S x ^ 2 = ∑ u ∈ S ×ˢ S, conj (chi (u.1+u.2) x) * conj (pair E u) := by
  rw [sq,proj,sum_mul_sum,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hh : chi (i+j) x = chi i x * chi j x := by
    simp only [chi,add_mul,AddChar.map_add_eq_mul]
  simp only [hh,pair,map_mul]
  ring

lemma proj_four (E S : Finset (ZMod p)) (x : ZMod p) :
    (↑(‖proj E S x‖^4) : ℂ) =
    ∑ z ∈ (S ×ˢ S) ×ˢ (S ×ˢ S), chi (z.2.1+z.2.2-(z.1.1+z.1.2)) x *
      (conj (pair E z.1) * pair E z.2) := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← norm_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,proj_sq,map_sum,sum_mul_sum,sum_product (S ×ˢ S) (S ×ˢ S)]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have hh : chi (v.1+v.2-(u.1+u.2)) x =
      chi (v.1+v.2) x * conj (chi (u.1+u.2) x) := by
    rw [chi,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
    rfl
  simp only [hh,map_mul,starRingEnd_apply,star_star]
  ring

theorem four_bound (E S : Finset (ZMod p)) :
    (𝔼 x, ‖proj E S x‖^4) ≤ mass E ^ 4 * S.addEnergy S := by
  have hnn : 0 ≤ 𝔼 x, ‖proj E S x‖^4 := expect_nonneg fun _ _ => by positivity
  have hp (u) : ‖pair E u‖ ≤ mass E ^ 2 := by
    rw [pair,norm_mul,sq]
    exact mul_le_mul (coef_le _ _) (coef_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (coef_le E u.1))
  rw [← abs_of_nonneg hnn,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_expect,
    addEnergy_eq_card_filter]
  simp only [proj_four,expect_sum_comm,← expect_mul,chi_expect,sub_eq_zero]
  apply (norm_sum_le _ _).trans
  let B := (S ×ˢ S) ×ˢ (S ×ˢ S)
  calc
    _ ≤ ∑ z ∈ B, if z.1.1+z.1.2 = z.2.1+z.2.2 then mass E ^ 4 else 0 := by
      apply sum_le_sum
      intro z _
      by_cases h : z.1.1+z.1.2 = z.2.1+z.2.2
      · rw [if_pos h,if_pos h.symm,one_mul,norm_mul,Complex.norm_conj,
          show (4:ℕ)=2+2 by rfl,pow_add]
        exact mul_le_mul (hp _) (hp _) (norm_nonneg _) (sq_nonneg _)
      · rw [if_neg h,if_neg (Ne.symm h),zero_mul,norm_zero]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

#print axioms proj_four
#print axioms four_bound


lemma indicator_cs (E : Finset (ZMod p)) (f : ZMod p → ℝ) :
    (𝔼 x, ind E x * f x)^2 ≤ mass E * (𝔼 x, ind E x * (f x)^2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (ind E) (fun x => ind E x*f x)
  simp only [mul_pow,ind_sq,ind_mass,← mul_assoc,← sq] at h
  simpa only [ind_sq] using h

lemma weighted_four (E S : Finset (ZMod p)) :
    weight E S ^ 4 ≤ mass E ^ 7 * (S.addEnergy S : ℝ) := by
  let f := fun x => ‖proj E S x‖
  have h₁ : weight E S ≤ 𝔼 x, ind E x * f x := by
    rw [← abs_of_nonneg (weight_nn E S),← Real.norm_eq_abs,← Complex.norm_real,← proj_ip]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact expect_le_expect fun x _ => by simp [f,Real.norm_eq_abs,abs_of_nonneg (ind_nn E x)]
  have hm : 0 ≤ mass E := by rw [← ind_mass]; exact expect_nonneg fun _ _ => ind_nn _ _
  have h₂ := (pow_le_pow_left₀ (weight_nn E S) h₁ 2).trans (indicator_cs E f)
  have h₃ := indicator_cs E (fun x => f x^2)
  have h₄ : (𝔼 x, ind E x * (f x ^ 2) ^ 2) ≤ mass E^4 * (S.addEnergy S : ℝ) := by
    apply le_trans _ (four_bound E S)
    apply expect_le_expect
    intro x _
    rw [← pow_mul]
    exact mul_le_of_le_one_left (by positivity) (ind_le _ _)
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ hm)
  have h₆ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  rw [mul_pow,← pow_mul] at h₆
  apply (h₆.trans (mul_le_mul_of_nonneg_left h₅ (sq_nonneg _))).trans_eq
  ring

lemma energy_ineq {β B w s e : ℝ} (hβ : 0 < β) (hB : 0 < B) (hs : 0 ≤ s)
    (he : 0 ≤ e) (hw : β ≤ B*w) (hf : w^4 ≤ β^7*e) (hu : s*β ≤ B) :
    s^3/B^7 ≤ e := by
  have h : 1 ≤ β^3 * (e*B^4) := by
    apply le_of_mul_le_mul_left _ (pow_pos hβ 4)
    have h₁ := pow_le_pow_left₀ hβ.le hw 4
    rw [mul_pow] at h₁
    rw [mul_one]
    apply (h₁.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq
    ring
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ s^3 * (β^3 * (e*B^4)) := le_mul_of_one_le_right (by positivity) h
    _ = (s*β)^3 * (e*B^4) := by ring
    _ ≤ B^3 * (e*B^4) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hu 3) (by positivity)
    _ = _ := by ring

lemma spectral_energy (he : E.Nonempty) {J : ℝ} (hj : 0 < J)
    (hd : len (E-E) ≤ J*len E) :
    (len (large E J))^3 / (2*J)^7 ≤ ((large E J).addEnergy (large E J) : ℝ) :=
  energy_ineq (mass_pos he) (by positivity) (Cube.len_nonneg _)
    (by positivity) (large_power he hj hd) (weighted_four E _) (large_size he hj hd).2.2

#print axioms weighted_four
#print axioms spectral_energy

end Cyclic.U3.Predict
end
