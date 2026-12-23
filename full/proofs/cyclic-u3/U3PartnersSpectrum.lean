import U3PartnersFibres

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

open Cyclic.Gowers (norm_chi autocorrR_pair parseval spectrum_nonneg)
open Cube (len_nonneg)

def ind (E : Finset (ZMod p)) (x : ZMod p) : ℝ := if x ∈ E then 1 else 0

omit [NeZero p] in
lemma ind_nn (D : Finset (ZMod p)) (x : ZMod p) : 0 ≤ ind D x := by
  unfold ind; split <;> norm_num

omit [NeZero p] in
lemma ind_le (D : Finset (ZMod p)) (x : ZMod p) : ind D x ≤ 1 := by
  unfold ind; split <;> norm_num

omit [NeZero p] in
lemma ind_sq (D : Finset (ZMod p)) (x : ZMod p) : ind D x ^ 2 = ind D x := by
  unfold ind; split <;> norm_num

lemma ind_mass (D : Finset (ZMod p)) : (𝔼 x, ind D x) = mass D := by
  simp only [Fintype.expect_eq_sum_div_card,ZMod.card,ind,mass,len,sum_boole]
  congr 3
  ext
  simp

lemma autocorr_mass (f : ZMod p → ℝ) : (𝔼 t, autocorrR f t) = (𝔼 x, f x)^2 := by
  have h (x : ZMod p) : (𝔼 t, f (x+t)) = 𝔼 t, f t :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  unfold autocorrR
  rw [expect_comm,sq]
  simp only [← mul_expect,h,← expect_mul]

lemma ac_support (D : Finset (ZMod p)) (t : ZMod p) :
    autocorrR (ind D) t * ind (D-D) t = autocorrR (ind D) t := by
  rw [autocorrR,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  by_cases h : x ∈ D
  · by_cases h' : x+t ∈ D
    · have ht : t ∈ D-D := by simpa using sub_mem_sub h' h
      simp [ind,ht]
    · simp [ind,h']
  · simp [ind,h]

lemma ac_le (D : Finset (ZMod p)) (t : ZMod p) :
    autocorrR (ind D) t ≤ mass D * ind (D-D) t := by
  rw [← ac_support D t]
  apply mul_le_mul_of_nonneg_right _ (ind_nn _ _)
  rw [← ind_mass]
  exact expect_le_expect (fun x _ => mul_le_of_le_one_right (ind_nn _ _) (ind_le _ _))

lemma ac_nn {f : ZMod p → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ZMod p) :
    0 ≤ autocorrR f t := expect_nonneg fun _ _ => mul_nonneg (hf _) (hf _)

def coef (E : Finset (ZMod p)) := hat (fun x => (ind E x : ℂ))
def power (E : Finset (ZMod p)) := spectrum (ind E)

lemma coef_le (E : Finset (ZMod p)) (x : ZMod p) : ‖coef E x‖ ≤ mass E := by
  rw [← ind_mass,coef,hat]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  exact expect_le_expect fun t _ => by simp [Real.norm_eq_abs,abs_of_nonneg (ind_nn E t)]

lemma power_mass (E : Finset (ZMod p)) : (∑ x, power E x) = mass E := by
  unfold power Gowers.spectrum
  rw [← ind_mass,parseval]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,ind_sq]

lemma power_energy (he : E.Nonempty) {J : ℝ} (hd : len (E-E) ≤ J*len E) :
    mass E ^ 3 ≤ J * ∑ x, power E x ^ 2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ (autocorrR (ind E)) (ind (E-E))
  simp only [ac_support,ind_sq,ind_mass,autocorr_mass] at h
  have hs : (𝔼 t, autocorrR (ind E) t ^ 2) = ∑ x, power E x ^ 2 := by
    simpa only [one_mul,power,sq] using autocorrR_pair (ind E) (ind E) 1
  have hu : mass (E-E) ≤ J*mass E := by
    rw [mass,mass,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd (Nat.cast_nonneg _)
  rw [hs] at h
  apply le_of_mul_le_mul_right _ (mass_pos he)
  have h' := h.trans (mul_le_mul_of_nonneg_left hu (sum_nonneg fun _ _ => sq_nonneg _))
  convert h' using 1 <;> ring

def large (E : Finset (ZMod p)) (J : ℝ) :=
  univ.filter fun x => mass E ^ 2 ≤ (2*J) * power E x

variable {J : ℝ}

lemma large_power (he : E.Nonempty) (hj : 0 < J) (hd : len (E-E) ≤ J*len E) :
    mass E ≤ (2*J) * ∑ x ∈ large E J, power E x := by
  have hp := mass_pos he
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have h (x) : (2*J)*power E x ^ 2 ≤
      (2*J)*mass E ^ 2 * (if mass E ^ 2 ≤ (2*J)*power E x then power E x else 0) +
      mass E ^ 2 * power E x := by
    have hx : 0 ≤ power E x := spectrum_nonneg _ _
    split
    · have hh : power E x ≤ mass E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (coef_le E x) 2
      rw [sq (power E x),← mul_assoc]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hx
    · next h =>
      rw [mul_zero,zero_add,sq (power E x),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (not_le.mp h).le hx
  have h' := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,power_mass,← sum_filter] at h'
  unfold large
  linarith only [h',power_energy he hd]

#print axioms power_energy
#print axioms large_power


def weight (E T : Finset (ZMod p)) := ∑ x ∈ T, power E x

lemma weight_nn (E T : Finset (ZMod p)) : 0 ≤ weight E T :=
  sum_nonneg fun _ _ => spectrum_nonneg _ _

lemma weight_lower (h : T ⊆ large E J) :
    len T * mass E ^ 2 ≤ (2*J)*weight E T := by
  rw [weight,mul_sum]
  apply le_trans _ (sum_le_sum (s := T) (fun x hx => (mem_filter.mp (h hx)).2))
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

lemma large_size (he : E.Nonempty) (hj : 0 < J) (hd : len (E-E) ≤ J*len E) :
    (large E J).Nonempty ∧ 1 ≤ 2*J * (len (large E J) * mass E) ∧
    len (large E J) * mass E ≤ 2*J := by
  have h := large_power he hj hd
  have hp := mass_pos he
  have hw : weight E (large E J) ≤ len (large E J) * mass E ^ 2 := by
    apply le_trans (sum_le_sum (s := large E J) fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (coef_le E x) 2)
    rw [sum_const,nsmul_eq_mul]
    exact le_rfl
  have h₁ : 1 ≤ 2*J*(len (large E J)*mass E) := by
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,mul_assoc (2*J),mul_assoc (len _),← sq]
    exact h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  refine ⟨?_,h₁,?_⟩
  · by_contra h'
    norm_num [not_nonempty_iff_eq_empty.mp h',len] at h₁
  have h₂ : weight E (large E J) ≤ mass E := by
    rw [← power_mass]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => spectrum_nonneg _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq]
  exact (weight_lower (Subset.refl _)).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

#print axioms large_size

end Cyclic.U3.Predict
end
