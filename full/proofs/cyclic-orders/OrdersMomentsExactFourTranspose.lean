import OrdersMomentsExactFourRespects

/-! On either short argument the two transposed characters agree to
small error. No local additivity across the two sampled endpoints
is needed, so no separate carry is charged there. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open scoped ComplexConjugate
namespace Skew
variable {p r d : ℕ} [NeZero p] {U : Fin d → ZMod p}
  {A : Fin r → ZMod p} {b : Fin r → ℤ} {δ : ℝ}

omit [NeZero p] in
lemma Contains.short (h : Contains U A b) {x : ZMod p} (hx : Bohr U δ x) :
    |center x| ≤ δ ∧ (∀ i, |center (A i * x)| ≤ δ) ∧
      (∀ i, |center ((b i:ZMod p) * x)| ≤ δ) ∧ |center ((total A b : ZMod p)*x)| ≤ δ := by
  have hs (z) (hz : z ∈ Set.range U) : |center (z*x)| ≤ δ := by
    obtain ⟨i,rfl⟩ := hz
    exact hx i
  exact ⟨by simpa using hs _ h.one,fun i => hs _ (h.freqs i),
    fun i => hs _ (h.coeffs i),hs _ h.sum⟩

lemma right_eq (A : Fin r → ZMod p) (b : Fin r → ℤ) (x : ZMod p) :
    right A b x = (Integration.offset A b x : ZMod p) := by
  simp [right,Integration.offset,zsmul_eq_mul]

lemma transpose_formula (A : Fin r → ZMod p) (b : Fin r → ℤ) (t x : ZMod p) :
    (∑ i, (carry (b i) t : ℝ)*center (A i*x)) - (Integration.offset A b x:ℝ)*center t =
      center ((total A b:ZMod p)*x)*center t -
        ∑ i, center ((b i:ZMod p)*t)*center (A i*x) := by
  have he := congrArg (· * center t) (Integration.total_expansion A b x)
  rw [sum_mul,add_mul] at he
  simp only [Integration.center_product (b _) t,sub_mul,sum_sub_distrib]
  have h (i) : ((b i:ℝ) * center t) * center (A i*x) =
      ((b i:ℝ)*center (A i*x))*center t := by ring
  simp only [h]
  linarith only [he]

omit [NeZero p] in
lemma product_error {a b : ZMod p} (h : |center a| ≤ δ ∨ |center b| ≤ δ) :
    |center a * center b| ≤ δ := by
  rw [abs_mul]
  rcases h with h|h
  · exact (mul_le_of_le_one_right (abs_nonneg _)
      ((center_bound _).trans (by norm_num))).trans h
  · exact (mul_le_of_le_one_left (abs_nonneg _)
      ((center_bound _).trans (by norm_num))).trans h

lemma swap (h : Contains U A b) {t x : ZMod p} (hx : Bohr U δ t ∨ Bohr U δ x) :
    ‖chi (left A b t) x - chi (right A b x) t‖ ≤ 8*((r+1:ℝ)*δ) := by
  rw [left,← Integration.e_combo,right_eq,← Integration.e_int_center]
  refine (phase_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [transpose_formula,add_mul,one_mul,add_comm]
  apply (abs_sub _ _).trans
  have h₁ : |center ((total A b:ZMod p)*x)*center t| ≤ δ := by
    apply product_error
    exact hx.elim (fun h' => .inr (h.short h').1) (fun h' => .inl (h.short h').2.2.2)
  have h₂ (i : Fin r) : |center ((b i:ZMod p)*t)*center (A i*x)| ≤ δ := by
    apply product_error
    exact hx.elim (fun h' => .inl ((h.short h').2.2.1 i))
      (fun h' => .inr ((h.short h').2.1 i))
  exact add_le_add h₁ ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s := univ) (fun i _ => h₂ i)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])))

lemma unit_product {x y u v : ℂ} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ‖x*conj y - u*conj v‖ ≤ ‖x-u‖ + ‖y-v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*conj v) _).trans ?_
  rw [← mul_sub,← sub_mul,← map_sub,norm_mul,norm_mul,hx,Complex.norm_conj,
    Complex.norm_conj,hv,one_mul,mul_one,add_comm]

lemma shift (h : Contains U A b) {t s z : ZMod p}
    (ht : Bohr U δ z ∨ Bohr U δ t) (hs : Bohr U δ z ∨ Bohr U δ s) :
    ‖chi (left A b z) (t-s) - chi (right A b t - right A b s) z‖ ≤ 16*((r+1:ℝ)*δ) := by
  have he (x y v : ZMod p) : chi (x-y) v = chi x v * conj (chi y v) := by
    rw [chi,chi,chi,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  rw [chi_sub,he]
  refine (unit_product (norm_chi _ _) (norm_chi _ _)).trans ?_
  linarith only [swap h ht,swap h hs]

end Skew
#print axioms Skew.shift
end Cyclic.Orders.NearFour.Exact
end
