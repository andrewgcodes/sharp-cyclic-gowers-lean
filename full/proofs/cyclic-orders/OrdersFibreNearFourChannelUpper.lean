import OrdersFibreNearFourChannelLower
import OrdersFibreNearFourClasses
import OrdersFibreNearFourEntropy

/-! The observation cost of any law concentrated on almost-constant
class restrictions. The proof uses only an averaged Parseval bound
for the residual, and allows coincident and empty ambient classes. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Channel
open Fourier
variable {G : Type} [Fintype G] [AddCommGroup G]
  {S : Finset (Fourier.Char G)} {n m : ℕ}

variable {X : Type} [DecidableEq X] {K δ : ℝ}

lemma card_le (hS : S.Nonempty) : (S.card:ℝ) ≤ Fintype.card G := by
  apply le_of_mul_le_mul_right _ (count_pos S hS)
  rw [← sq,← power_zero,← total_power]
  exact single_le_sum (s := univ) (fun x _ => power_nonneg S x) (mem_univ 0)

lemma domination (hS : S.Nonempty) (hk : 0 < K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
    (u : Fourier.Char G → X) (hu : ((S.image u).card:ℝ) ≤ K) (P : Law G)
    (he : ∀ w, 0 < P.mass w → ∀ x ∈ S, ∀ y ∈ S, u x = u y → ‖(x-y) w - 1‖ ≤ δ) :
    ∃ (Q : Law G) (r : G → ℝ), (∀ x, 0 ≤ r x) ∧ (∑ x, r x) ≤ 4*K*δ^2 ∧
      ∀ x, ((weight S hS).conv P).mass x ≤
        (16*K^3*Fintype.card G/S.card) * (Q.mass x)^2 + r x := by
  let D := (Fintype.card G:ℝ)
  let N := (S.card:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hN : 0 < N := count_pos S hS
  let Q := Law.weighted (classes S u) (D*N) (by positivity)
    (classes_nn S u) (classes_total S u)
  let r := fun x => 4*K/(D*N) * P.avg (fun w => ‖residue S u w x‖^2)
  refine ⟨Q,r,?_,?_,?_⟩
  · intro x
    exact mul_nonneg (by positivity : 0 ≤ 4*K/(D*N)) (P.le_avg (fun _ _ => sq_nonneg _))
  · unfold r
    rw [← mul_sum,← Law.avg_sum]
    have h₀ : P.avg (fun w => ∑ x, ‖residue S u w x‖^2) ≤ D*N*δ^2 :=
      P.avg_of_le (fun w hw => error_sq S u w (he w hw))
    apply (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 4*K/(D*N))).trans_eq
    field_simp
  · intro x
    rw [conv_mass]
    change _ ≤ 16*K^3*D/N * (classes S u x/(D*N))^2 +
      4*K/(D*N) * P.avg (fun w => ‖residue S u w x‖^2)
    rw [← Law.avg_smul,← P.avg_const (16*K^3*D/N * (classes S u x/(D*N))^2),← Law.avg_add]
    refine P.avg_mono fun w _ => ?_
    apply (weight_compare S hS K hd (x-w)).trans
    apply (mul_le_mul_of_nonneg_left (fourth_split S u hu w x)
      (by positivity : 0 ≤ K/(D*N^3))).trans_eq
    change K/(D*N^3)*(16*K^2*(classes S u x)^2 + 4*N^2*‖residue S u w x‖^2) = _
    field_simp

lemma cost_bound (hS : S.Nonempty) (hk : 1 ≤ K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
    (u : Fourier.Char G → X) (hu : ((S.image u).card:ℝ) ≤ K) (P : Law G)
    (he : ∀ w, 0 < P.mass w → ∀ x ∈ S, ∀ y ∈ S, u x = u y → ‖(x-y) w - 1‖ ≤ δ) :
    (weight S hS).cost P ≤ Real.log 128 + 4*Real.log K +
       16*K*δ^2*Real.log (2*Fintype.card G) := by
  have hk' := zero_lt_one.trans_le hk
  have hN := count_pos S hS
  have hD : 0 < (Fintype.card G:ℝ) := by positivity
  have h₁ := H_base S hS K hk' hd
  obtain ⟨Q,r,hr,hr',hc⟩ := domination hS hk' hd u hu P he
  have hB : 1 ≤ 16*K^3*Fintype.card G/S.card := by
    rw [le_div_iff₀ hN,one_mul]
    refine (card_le hS).trans (le_mul_of_one_le_left hD.le ?_)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)
  have h₂ := robust_entropy _ Q hB r hr hc
  have hlog : 0 ≤ Real.log (2*Fintype.card G) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ Fintype.card G :=
      by exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
    linarith
  have h₃ := mul_le_mul_of_nonneg_right hr' hlog
  rw [Real.log_div (by positivity) hD.ne',Real.log_mul hk'.ne' hN.ne'] at h₁
  rw [show 8 * (16*K^3*Fintype.card G/S.card) =
      128*K^3*Fintype.card G/S.card by ring,Real.log_div (by positivity) hN.ne',
      Real.log_mul (by positivity) hD.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  unfold Law.cost
  linarith only [h₁,h₂,h₃]

lemma cost_dyadic (hn : 2 ≤ n) (hG : Real.log (Fintype.card G) ≤ (2:ℝ)^n)
    (hS : S.Nonempty) (hd : ((S+S).card:ℝ) ≤ (2:ℝ)^n*S.card)
    (u : Fourier.Char G → X) (hu : ((S.image u).card:ℝ) ≤ (2:ℝ)^n) (P : Law G)
    (he : ∀ w, 0 < P.mass w → ∀ x ∈ S, ∀ y ∈ S, u x = u y → ‖(x-y) w - 1‖ ≤ eps (10*n)) :
    (weight S hS).cost P ≤ 32*n := by
  have hK : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  apply (cost_bound hS hK hd u hu P he).trans
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : Real.log (2*Fintype.card G) ≤ 2 * (2:ℝ)^n := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have h₁ : eps (10*n) ≤ 1/(2:ℝ)^n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hε : 0 ≤ eps (10*n) := by unfold eps; positivity
  have ht : 16*(2:ℝ)^n*eps (10*n)^2*Real.log (2*Fintype.card G) ≤ 32 := by
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 16*(2:ℝ)^n*eps (10*n)^2)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hε h₁ 2) (by positivity : 0 ≤ 16*(2:ℝ)^n)) (by positivity : 0 ≤ 2*(2:ℝ)^n)).trans_eq
    field_simp
    ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow,Real.log_pow]
  push_cast
  linarith only [ht,h₂,hn',mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms cost_dyadic
end Channel
end Cyclic.Orders.NearFour
end
