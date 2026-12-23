import SharpDefs

/-! Error estimates for the regularity transfer. In particular the L¹
error is charged before choosing any of the model-specific tolerances. -/
noncomputable section
namespace Cyclic.Sharp.Regular
open Finset Gowers
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {H : Type} [Fintype H] [AddCommGroup H]

lemma U4_small {e : H → ℂ} (he : ∀ x, ‖e x‖ ≤ 4) :
    U 4 e ^ 16 ≤ (4:ℝ)^15 * (𝔼 x, ‖e x‖) := by
  rw [show 16 = (2:ℕ)^4 by decide, U_pow_norm, mixed]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro h _
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [cube,norm_prod,← mul_prod_erase _ _ (mem_univ ∅)]
  rw [norm_twist,vertex_empty,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ (univ : Finset (Finset (Fin 4))).erase ∅, (4:ℝ) := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_twist]; exact he _
    _ = _ := by rw [prod_const];congr 1

lemma U4_gap {v w : H → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x, ‖v x - w x‖ ≤ r) : U 4 v ≤ U 4 w + r := by
  let g := fun x => (r:ℂ)⁻¹ * (v x - w x)
  have hb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    rw [show g x = _ from rfl,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact h x
  have hv : v = fun x => w x + (r:ℂ)*g x := by
    funext x
    have hne : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [g,mul_inv_cancel_left₀ hne,add_sub_cancel]
  rw [hv]
  apply (U_add_le _ _ _).trans
  rw [U_const_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact add_le_add le_rfl (mul_le_of_le_one_right hr.le (U_one_bound _ hb))

variable {δ η : ℝ} {f s e r v : H → ℂ}

lemma structured_large (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ x, ‖s x‖ ≤ 1) (hr : ∀ x, ‖r x‖ ≤ 2)
    (he : (𝔼 x, ‖e x‖) ≤ (δ/8)^16 / 4^15)
    (hu : U 4 r ≤ δ/8) (hd : ∀ x, f x = s x + e x + r x) (hl : δ ≤ U 4 f) :
    δ/2 ≤ U 4 s := by
  have h₀ (x) : ‖e x‖ ≤ 4 := by
    have heq : e x = (f x - r x) - s x := by rw [hd];abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (f x) (r x),hf x,hs x,hr x])
  have h1 : U 4 e ≤ δ/8 := by
    apply (pow_le_pow_iff_left₀ (U_nonneg _ _) (by positivity) (by decide : (16:ℕ) ≠ 0)).mp
    exact (U4_small h₀).trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 4^15)).mp he)
  have h2 := U_add_le 4 (fun x => s x + e x) r
  rw [← show f = _ from funext hd] at h2
  linarith [U_add_le 4 s e]

def pairing (f v : H → ℂ) := 𝔼 x, f x * conj (v x)

omit [AddCommGroup H] in
lemma pairing_small (hv : ∀ x, ‖v x‖ ≤ 1) :
    ‖pairing e v‖ ≤ 𝔼 x, ‖e x‖ := by
  apply (RCLike.norm_expect_le (K := ℂ) (f := fun x => e x * conj (v x))).trans
  apply expect_le_expect
  intro x _
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv x)

lemma pairing_lower {g : H → ℂ} (hv : ∀ x, ‖v x‖ ≤ 1)
    (hsg : ∀ x, ‖s x - g x‖ ≤ η/8)
    (he : (𝔼 x, ‖e x‖) ≤ η/8) (hr : ‖pairing r v‖ ≤ η/4)
    (hd : ∀ x, f x = s x + e x + r x) (hp : 7*η/8 ≤ ‖pairing g v‖) :
    η/4 ≤ ‖pairing f v‖ := by
  have hdiff := (pairing_small (e := fun x => s x - g x) hv).trans
    (expect_le univ_nonempty fun x _ => hsg x)
  have hx := (pairing_small hv).trans he
  have h1 : pairing f v = pairing s v + pairing e v + pairing r v := by
    simp only [pairing,hd,add_mul,expect_add_distrib]
  simp only [pairing,sub_mul,expect_sub_distrib] at hdiff
  change ‖pairing s v - pairing g v‖ ≤ η/8 at hdiff
  rw [norm_sub_rev] at hdiff
  have h2 := norm_sub_norm_le (pairing g v) (pairing s v)
  have h3 := norm_sub_norm_le (pairing s v) (pairing s v + pairing e v)
  have h4 := norm_sub_norm_le (pairing s v + pairing e v) (pairing f v)
  rw [h1] at h4 ⊢
  simp only [sub_add_cancel_left,norm_neg] at h3 h4
  linarith [norm_nonneg (pairing r v)]

#print axioms structured_large
#print axioms pairing_lower
end Cyclic.Sharp.Regular
