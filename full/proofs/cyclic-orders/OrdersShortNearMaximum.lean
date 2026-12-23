import OrdersPartnersNearDefs
import OrdersShortFourth
import OrdersShortNearScale

/-! The support maximum has second moment at most the number of
vertices. Real exponents are kept in the tail bound. Only the summable
numerical majorant for the fourth moment rounds the exponent up. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ} {ε : ℝ} {Ω H : Type} [Fintype Ω]

def maximum (X : Word d → Ω → H) (Z : Word d → H → ℝ) (x : Ω) : ℝ :=
  univ.sup' univ_nonempty fun w => |Z w (X w x)|

omit [Fintype Ω] in
lemma le_maximum (X : Word d → Ω → H) (Z : Word d → H → ℝ) (w : Word d) (x : Ω) :
    |Z w (X w x)| ≤ maximum X Z x := le_sup' (fun w => |Z w (X w x)|) (mem_univ w)

omit [Fintype Ω] in
lemma maximum_nonneg (X : Word d → Ω → H) (Z : Word d → H → ℝ) (x : Ω) :
    0 ≤ maximum X Z x := (abs_nonneg _).trans (le_maximum X Z ∅ x)

lemma tail_maximum (ν : Law Ω) (X : Word d → Ω → H) (Z : Word d → H → ℝ) (u : ℝ) :
    tail ν X Z u = Scalar.tail ν (maximum X Z) u := by
  unfold tail Scalar.tail
  apply congrArg ν.probability
  funext x
  rw [abs_of_nonneg (maximum_nonneg _ _ _),maximum,lt_sup'_iff]
  simp

lemma tail_mono (ν : Law Ω) (X : Word d → Ω → H) (Z : Word d → H → ℝ)
    {u v : ℝ} (hu : u ≤ v) : tail ν X Z v ≤ tail ν X Z u := by
  apply ν.probability_mono
  rintro x ⟨w,hw⟩
  exact ⟨w,hu.trans_lt hw⟩

theorem maximum_second (ν : Law Ω) (X : Word d → Ω → H) (Z : Word d → H → ℝ)
    (hs : (𝔼 w, ν.avg (fun x => Z w (X w x)^2)) ≤ 1) :
    ν.avg (fun x => maximum X Z x ^ 2) ≤ (2:ℝ)^d := by
  have he (x) : maximum X Z x ^ 2 ≤ ∑ w, Z w (X w x)^2 := by
    obtain ⟨w,hw,hmax⟩ := exists_mem_eq_sup' univ_nonempty (fun w => |Z w (X w x)|)
    rw [maximum,hmax,sq_abs]
    exact single_le_sum (f := fun w => Z w (X w x)^2) (fun _ _ => sq_nonneg _) hw
  refine (ν.avg_mono (fun x _ => he x)).trans ?_
  rw [Law.avg_sum]
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul] at hs
  simpa only [Word,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hs

lemma initial (d : ℕ) {p T : ℝ} (hp : 0 < p) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {Ω : Type} [Fintype Ω] (ν : Law Ω) (Y : Ω → ℝ),
      ν.avg (fun x => Y x ^ 2) ≤ (2:ℝ)^d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      Scalar.tail ν Y ((A:ℝ)*(1+t)^p) ≤ Real.exp (-t) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 ((2:ℝ)^d * Real.exp T))
  have ha := le_of_max_le_left hA.le
  have hb := le_of_max_le_right hA.le
  refine ⟨A,by exact_mod_cast ha,?_⟩
  intro Ω _ ν Y hy t ht hle
  let u := (A:ℝ)*(1+t)^p
  have h₁ : (A:ℝ) ≤ u := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by linarith) hp.le)
  have hu : 0 < u := by linarith only [ha,h₁]
  have h₂ : (2:ℝ)^d * Real.exp t ≤ u^2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity : 0 ≤ (2:ℝ)^d)).trans
      (hb.trans (h₁.trans (le_self_pow₀ (ha.trans h₁) (by decide))))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < u^2)
  refine ((Scalar.chebyshev ν Y hu.le).trans hy).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact h₂

lemma fourth_real {p : ℝ} (hp : 0 < p) {A : ℕ} (ha : 1 ≤ A)
    (ν : Law Ω) (Y : Ω → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → Scalar.tail ν Y ((A:ℝ)*(1+t)^p) ≤ Real.exp (-t)) :
    ν.avg (fun x => Y x^4) ≤ (A:ℝ)^4 + ∑' j, Scalar.cost A ⌈p⌉₊ j := by
  refine Scalar.fourth_bound ha (Nat.ceil_pos.mpr hp) ν Y ?_
  intro t ht
  refine le_trans ?_ (h t ht)
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1+t by linarith) (Nat.le_ceil p)
  rw [Real.rpow_natCast] at hh
  exact ν.probability_mono fun _ hw =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg A)) hw

#print axioms maximum_second
#print axioms initial
#print axioms fourth_real
end Cyclic.Orders.Near
end
