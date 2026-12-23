import DenomExact
import DenomExactInterop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round

/-! Elementary character estimates for a single observation.
No integration is needed. We construct an exact finite quadrature
for whatever finite set of frequencies the proof uses. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


def phase (t : ℝ) := Complex.exp (Complex.I * (↑(2*Real.pi*t) : ℂ))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,mul_add,Complex.ofReal_add,Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_half : phase (1/2) = -1 := by
  rw [phase,show 2*Real.pi*(1/2) = Real.pi by ring,mul_comm,Complex.exp_pi_mul_I]

theorem phase_int (m : ℤ) : phase m = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

theorem phase_period (x : ℝ) (m : ℤ) : phase (x-m) = phase x := by
  rw [phase_sub,phase_int,map_one,mul_one]

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_mul (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem chord_lower (x : ℝ) : 4 * |x - round x| ≤ ‖phase x - 1‖ := by
  let t := x - round x
  have hp := Real.pi_pos
  have ht : |t| ≤ 1/2 := abs_sub_round x
  have ha : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  have hs := Real.mul_abs_le_abs_sin ha
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [← phase_period x (round x),phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*(x-round x)/2 = Real.pi*t by unfold t; ring, Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|t| ≤ _
  linarith only [hs]

theorem chord_upper (x : ℝ) : ‖phase x - 1‖ ≤ 8 * |x| := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

def partialSum (n : ℕ) (x : ℝ) := ∑ i ∈ range n, phase x ^ i
def kernel (n : ℕ) (x : ℝ) : ℝ := ‖partialSum n x‖^2

theorem kernel_nonneg (n : ℕ) (x : ℝ) : 0 ≤ kernel n x := sq_nonneg _

theorem kernel_zero (n : ℕ) : kernel n 0 = (n:ℝ)^2 := by
  simp [kernel,partialSum]

theorem kernel_expand (n : ℕ) (t x : ℝ) :
    kernel n t * (phase x).re =
      ∑ i ∈ range n, ∑ j ∈ range n, (phase (x + (i*t-j*t))).re := by
  rw [← Complex.re_ofReal_mul, kernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    partialSum,map_sum,Finset.sum_mul_sum,Finset.sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [phase_add,phase_sub,phase_mul,phase_mul,mul_comm]

theorem kernel_tail (l : ℕ) (x : ℝ) :
    kernel l x * ‖phase x - 1‖^2 ≤ 4 := by
  rw [kernel,← mul_pow,← norm_mul,partialSum,geom_sum_mul]
  have h := norm_sub_le (phase x ^ l) 1
  rw [norm_pow,norm_phase,one_pow,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

theorem kernel_peak {x : ℝ} {m : ℤ} (hk : 0 < k)
    (hx : |x - m| ≤ 1/(16*k)) : (k:ℝ)^2/4 ≤ kernel k x := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h (i) (hi : i ∈ range k) : (1:ℝ)/2 ≤ (phase x ^ i).re := by
    have hi' : (i:ℝ) ≤ k := Nat.cast_le.mpr (mem_range.mp hi).le
    have hc : ‖phase x ^ i - 1‖ ≤ 1/2 := by
      rw [← phase_period x m,← phase_mul]
      apply (chord_upper _).trans
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul hi' hx (abs_nonneg _) hp.le)
        (show (0:ℝ) ≤ 8 by norm_num)).trans_eq
      field_simp
      ring
    have he := (Complex.abs_re_le_norm _).trans hc
    rw [Complex.sub_re,Complex.one_re] at he
    linarith [(abs_le.mp he).1]
  have hsum := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,← Complex.re_sum] at hsum
  have hh : (k:ℝ)*(1/2) ≤ ‖partialSum k x‖ := hsum.trans (Complex.re_le_norm _)
  exact (show (k:ℝ)^2/4 = (k*(1/2:ℝ))^2 by ring).le.trans
    (pow_le_pow_left₀ (by positivity) hh 2)

#print axioms kernel_tail
#print axioms kernel_peak

abbrev Character (V : Type) [AddCommGroup V] := V →+ ℝ

def Orthogonal (χ : ι → Character V) (S : Finset V) :=
  ∀ x ∈ S, x ≠ 0 → ∑ i, phase (χ i x) = 0

theorem half_shift [Module ℚ V] {x : V} (hx : x ≠ 0) :
    ∃ φ : Character V, φ x = 1/2 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hx
  let g := (Rat.castHom ℝ).toAddMonoidHom.comp f.toAddMonoidHom
  have he : g x = 1 := by
    change (f x : ℝ) = _
    rw [hf,Rat.cast_one]
  exact ⟨(1/2:ℝ) • g,by rw [AddMonoidHom.smul_apply,he,smul_eq_mul,mul_one]⟩

/-- Double the finite sample with a translate that cancels the new
frequency. Each old zero remains zero under the translation. -/
theorem quadrature [Module ℚ V] (S : Finset V) :
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → Character V),
      (∃ i, χ i = 0) ∧ Orthogonal χ S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ => 0,⟨(),rfl⟩,by simp [Orthogonal]⟩
  | @insert x S _ ih =>
    obtain ⟨ι,inst,χ,⟨i,hi⟩,hχ⟩ := ih
    by_cases hx : x = 0
    · refine ⟨ι,inst,χ,⟨i,hi⟩,?_⟩
      intro y hy hne
      exact hχ y ((mem_insert.mp hy).resolve_left (by rw [hx]; exact hne)) hne
    obtain ⟨φ,hφ⟩ := half_shift hx
    let ψ : Bool × ι → Character V := fun p => if p.1 then χ p.2 + φ else χ p.2
    refine ⟨Bool × ι,inferInstance,ψ,⟨(false,i),by simp [ψ,hi]⟩,?_⟩
    intro y hy hne
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [ψ,if_true,Bool.false_eq_true,if_false,AddMonoidHom.add_apply,phase_add,
      ← Finset.sum_mul]
    rcases mem_insert.mp hy with rfl|hy'
    · rw [hφ,phase_half,mul_neg_one,neg_add_cancel]
    · rw [hχ _ hy' hne,zero_mul,zero_add]

#print axioms quadrature

end Cyclic.Denom.Scalar
end
