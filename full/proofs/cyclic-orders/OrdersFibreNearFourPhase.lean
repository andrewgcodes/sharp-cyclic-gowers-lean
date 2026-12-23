import OrdersFibreNearFourDefs
import OrdersMomentsNearFourDistance

/-! On a finite grid the periodized tent is exactly an autocorrelation.
This gives positivity with no Fourier approximation. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

open Selector

namespace Phase
def wave (α : ℝ) (x : ZMod p) := e (α*((x.val:ℝ)/p))

lemma count (y : ZMod p) :
    (univ.filter (fun x : ZMod p => x.val + y.val < p)).card = p-y.val := by
  rw [← card_image_of_injective _ (ZMod.val_injective p)]
  convert card_range (p-y.val) using 2
  ext n
  rw [mem_image,mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Nat.lt_sub_of_add_lt (mem_filter.mp hx).2
  · intro hn
    have he : (n : ZMod p).val = n := ZMod.val_natCast_of_lt (by omega)
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,by rw [he]; omega⟩,he⟩

lemma wrap (α : ℝ) (y x : ZMod p) :
    conj (wave α x) * wave α (x+y) =
      if x.val + y.val < p then e (α*(y.val/p:ℝ)) else e (α*((y.val/p:ℝ)-1)) := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [wave,wave,← e_neg,← phase_sum]
  split_ifs with h
  · rw [ZMod.val_add_of_lt h,Nat.cast_add]
    congr 1; ring
  · rw [ZMod.val_add_of_le (le_of_not_gt h),Nat.cast_sub (le_of_not_gt h),Nat.cast_add]
    congr 1; field_simp; ring

theorem autocorrelation (α : ℝ) : phi (p := p) α = autocorr (wave α) := by
  funext y
  rw [autocorr,Fintype.expect_eq_sum_div_card]
  simp only [wrap]
  have hw : (univ.filter (fun x : ZMod p => ¬ x.val + y.val < p)).card = y.val := by
    have hh := card_filter_add_card_filter_not (s := univ) (fun x : ZMod p => x.val + y.val < p)
    rw [count,card_univ,ZMod.card] at hh
    have := y.val_lt
    omega
  rw [sum_ite, sum_const,sum_const,count,hw,ZMod.card,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub y.val_lt.le]
  simp only [phi,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

lemma coefficient (α : ℝ) (ξ : ZMod p) :
    hat (phi α) ξ = ↑(‖hat (wave α) ξ‖^2 : ℝ) := by rw [autocorrelation,hat_autocorr]

lemma score_formula (u : ZMod p → ℝ) (α : ℝ) :
    score (autocorrR u) (phi α) = ∑ ξ, spectrum u ξ * ‖hat (wave α) ξ‖^2 := by
  have hh : (𝔼 y, (↑(autocorrR u y):ℂ) * phi α y) =
      ↑(∑ ξ, spectrum u ξ * ‖hat (wave α) ξ‖^2) := by
    have hm (a t : ZMod p) :
        ↑(autocorrR u t) * (↑(‖hat (wave α) a‖^2 : ℝ) * chi a t) =
        ↑(autocorrR u t) * chi a t * ↑(‖hat (wave α) a‖^2 : ℝ) := by ring
    simp only [autocorrelation,autocorr_expansion,Complex.ofReal_sum,Complex.ofReal_mul,
      mul_sum,hm,expect_sum_comm,← expect_mul,autocorrR_chi]
  simpa only [score,Complex.re_expect,Complex.re_ofReal_mul,Complex.ofReal_re] using
    congrArg Complex.re hh

lemma hat_sub (α : ℝ) (ξ : ZMod p) :
    hat (fun y => phi α y - chi ξ y) ξ = hat (phi α) ξ - 1 := by
  have he (y : ZMod p) : chi ξ y * conj (chi ξ y) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
  simp only [hat,sub_mul,expect_sub_distrib,he,Fintype.expect_const]

lemma coeff_close (α : ℝ) (ξ : ZMod p) :
    |‖hat (wave α) ξ‖^2 - 1| ≤ distance (phi α) (chi ξ) := by
  let F := fun y => phi α y - chi ξ y
  have hb : ‖hat F ξ‖^2 ≤ ∑ a, ‖hat F a‖^2 :=
    single_le_sum (s := univ) (fun a _ => sq_nonneg ‖hat F a‖) (mem_univ ξ)
  rw [parseval] at hb
  have ha : ‖hat F ξ‖ ≤ distance (phi α) (chi ξ) := by
    apply le_of_sq_le_sq _ (distance_nonneg _ _)
    rw [distance_sq]
    exact hb
  unfold F at ha
  rw [hat_sub,coefficient,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at ha
  exact ha

end Phase

theorem phi_nonneg (u : ZMod p → ℝ) (α : ℝ) :
    0 ≤ score (autocorrR u) (phi α) := by
  rw [Phase.score_formula]
  exact sum_nonneg fun i _ => mul_nonneg (spectrum_nonneg _ i) (sq_nonneg _)

theorem phi_close (u : ZMod p → ℝ) (α : ℝ) (ξ : ZMod p)
    (h : distance (phi α) (chi ξ) ≤ 1/2) :
    spectrum u ξ / 2 ≤ score (autocorrR u) (phi α) := by
  rw [Phase.score_formula]
  apply le_trans _ (single_le_sum (s := univ)
    (fun i _ => mul_nonneg (spectrum_nonneg u i) (sq_nonneg _)) (mem_univ ξ))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by
    linarith [(abs_le.mp ((Phase.coeff_close α ξ).trans h)).1]) (spectrum_nonneg _ _)

#print axioms Phase.autocorrelation
#print axioms phi_nonneg
#print axioms phi_close
end Cyclic.Orders.NearFour
end
