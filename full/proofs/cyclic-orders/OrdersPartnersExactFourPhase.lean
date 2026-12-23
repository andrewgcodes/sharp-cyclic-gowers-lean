import OrdersPartnersExactFourGraph

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fresh
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise Real
open U3Network Denom.Exact
open Cube (len)
variable {p d R h a n m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

variable [NeZero p]

def letter (θ v : Plane p) (R : ℕ) (j : Digit R) : ℂ :=
  chi θ (((j.val:ℤ) - R) • v)

def digitFactor (θ v : Plane p) (R : ℕ) : ℂ :=
  ((2*R+1:ℕ):ℂ)⁻¹ * ∑ j, letter θ v R j

lemma chi_sum (θ : Plane p) (A : Finset (Fin d)) (P : Fin d → Plane p) :
    chi θ (∑ i ∈ A, P i) = ∏ i ∈ A, chi θ (P i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

lemma coeff_product (θ : Plane p) (P : Fin d → Plane p) (R : ℕ) :
    coeff (paint P R) θ = ∏ i, digitFactor θ (P i) R := by
  rw [coeff,paint,integral_map,integral]
  simp only [Law.unif,card_raw,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
    Nat.cast_pow,inv_pow,ev,chi_sum,← mul_sum,digitFactor,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.prod_sum (fun i => letter θ (P i) R)]
  rfl

lemma factor_small (θ v : Plane p) (R : ℕ) : ‖digitFactor θ v R‖ ≤ 1 := by
  rw [digitFactor,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  apply (norm_sum_le _ _).trans
  simp [letter,Digit]

lemma chi_nat (θ v : Plane p) (j : ℕ) : chi θ (j • v) = chi θ v ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul,chi_add,ih,pow_succ]

lemma letter_sum (θ v : Plane p) (R : ℕ) :
    ∑ j, letter θ v R j = (∑ i ∈ range (2*R+1), chi θ v ^ i) * conj (chi θ (R • v)) := by
  rw [← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [letter,sub_smul,natCast_zsmul,natCast_zsmul,chi_sub,chi_nat θ v j.val]

lemma factor_chord (θ v : Plane p) (R : ℕ) :
    ((2*R+1:ℕ):ℝ) * ‖digitFactor θ v R‖ * ‖chi θ v - 1‖ ≤ 2 := by
  rw [digitFactor,norm_mul,norm_inv,Complex.norm_natCast,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,letter_sum,norm_mul,Complex.norm_conj,
    norm_chi,mul_one,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_chi,one_pow,norm_one]; norm_num)

lemma coeff_le_factor (θ : Plane p) (P : Fin d → Plane p) (R : ℕ) (i : Fin d) :
    ‖coeff (paint P R) θ‖ ≤ ‖digitFactor θ (P i) R‖ := by
  rw [coeff_product,norm_prod,← mul_prod_erase univ _ (mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => factor_small _ _ _))

lemma phase_chord (θ v : Plane p) :
    4*|((U3.Lifts.dot θ v).valMinAbs:ℝ)| ≤ p * ‖chi θ v - 1‖ := by
  let a := U3.Lifts.dot θ v
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ha : |(a.valMinAbs:ℝ)| * 2 ≤ p := by
    have hl := a.natAbs_valMinAbs_le
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (show a.valMinAbs.natAbs*2 ≤ p by omega)
  rw [U3.Lifts.chord θ v a.valMinAbs (ZMod.coe_valMinAbs _)]
  have hab : |π * a.valMinAbs / p| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos,div_le_iff₀ hp]
    nlinarith [Real.pi_pos]
  have he := Real.mul_abs_le_abs_sin hab
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos,
      show 2 / π * (π * |(a.valMinAbs:ℝ)| / p) = 2*|(a.valMinAbs:ℝ)|/p by
        field_simp] at he
  change 4*|(a.valMinAbs:ℝ)| ≤ _
  linarith only [(div_le_iff₀ hp).mp he]

lemma phase (a n : ℕ) (P : Fin d → ZMod p) (θ : Plane p)
    (hθ : θ ∈ spectrum (paint (vertical P) (width a n d))) (i : Fin d) :
    |((U3.Lifts.dot θ (0,P i)).valMinAbs:ℝ)| ≤ p/(16*(d+1:ℝ)*2^(a*n)) := by
  let R := width a n d
  let v : Plane p := (0,P i)
  have hf : 1/2 ≤ ‖digitFactor θ v R‖ :=
    (mem_filter.mp hθ).2.trans (coeff_le_factor _ _ _ i)
  have hr : (R:ℝ) ≤ ((2*R+1:ℕ):ℝ) * ‖digitFactor θ v R‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    push_cast
    linarith
  have hc := (mul_le_mul_of_nonneg_right hr (norm_nonneg (chi θ v - 1))).trans
    (factor_chord _ _ _)
  rw [show 16*(d+1:ℝ)*2^(a*n) = (R:ℝ) by unfold R width; push_cast; rfl,
    le_div_iff₀ (show 0 < (R:ℝ) by unfold R width; positivity)]
  change |((U3.Lifts.dot θ v).valMinAbs:ℝ)| * R ≤ _
  linarith only [mul_le_mul_of_nonneg_right (phase_chord θ v) (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) p), Nat.cast_nonneg (α:=ℝ) p]

#print axioms phase

end Cyclic.Orders.NearFour.Exact.Fresh
end
