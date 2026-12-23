import OrdersLowerNearFourWordDefs

/-! One factor costs at most one letter in the symmetric alphabet.
We express Fourier support as vanishing against all longer characters,
including the degenerate case of the empty product. -/
noncomputable section
namespace Cyclic.Orders.NearFour.WordProof
open Finset
open scoped Classical Pointwise ComplexConjugate
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G] {S T : Finset (Fourier.Char G)} {m : ℕ}

def single (x : Fourier.Char G) (w : G) : ℝ := (1+(x w).re)/2

omit [Fintype G] in
lemma single_zero (x : Fourier.Char G) : single x 0 = 1 := by
  simp [single]

lemma single_nonneg (x : Fourier.Char G) (w : G) : 0 ≤ single x w := by
  have h := Complex.re_le_norm (-(x w))
  rw [Complex.neg_re,norm_neg,AddChar.norm_apply] at h
  unfold single
  linarith

lemma single_le (x : Fourier.Char G) (w : G) : single x w ≤ 1 := by
  have h := Complex.re_le_norm (x w)
  rw [AddChar.norm_apply] at h
  unfold single
  linarith

lemma single_loss (x : Fourier.Char G) (w : G) : single x w = 1 - ‖x w - 1‖^2/4 := by
  rw [single,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    AddChar.norm_apply]
  simp only [map_one,mul_one]
  ring

omit [Fintype G] in
lemma single_eval (x : Fourier.Char G) (w : G) [Finite G] :
    (single x w : ℂ) = (2 + (x w + (-x) w))/4 := by
  rw [single,AddChar.neg_apply,AddChar.map_neg_eq_conj,Complex.add_conj]
  push_cast
  ring

def Supported (S : Finset (Fourier.Char G)) (m : ℕ) (f : G → ℝ) : Prop :=
  ∀ y : Fourier.Char G, y ∉ m • S → (∑ w, y w * (f w:ℂ)) = 0

lemma supported_one (S : Finset (Fourier.Char G)) : Supported S 0 (fun _ => 1) := by
  intro y hy
  have hn : y ≠ 0 := fun h => hy (show y ∈ (0 : Finset (Fourier.Char G)) from mem_zero.mpr h)
  simp only [Complex.ofReal_one,mul_one,y.sum_eq_ite,if_neg hn]

lemma Supported.step {x : Fourier.Char G} (h₀ : 0 ∈ S) (hx : x ∈ S) (hn : -x ∈ S)
    {f : G → ℝ} (h : Supported S m f) : Supported S (m+1) (fun w => single x w * f w) := by
  intro y hy
  have h₁ := h y (fun z => hy (nsmul_subset_nsmul_right h₀ (Nat.le_succ _) z))
  have h₂ : y+x ∉ m • S := by
    intro h'
    apply hy
    rw [succ_nsmul]
    simpa only [add_neg_cancel_right] using add_mem_add h' hn
  have h₃ : y+(-x) ∉ m • S := by
    intro h'
    apply hy
    rw [succ_nsmul]
    simpa only [neg_add_cancel_right] using add_mem_add h' hx
  have he (w : G) :
      y w * ((single x w * f w : ℝ):ℂ) =
      (2 * (y w * (f w:ℂ)) + (y+x) w * (f w:ℂ) + (y + -x) w * (f w:ℂ))/4 := by
    rw [Complex.ofReal_mul,single_eval,AddChar.add_apply,AddChar.add_apply]
    ring
  simp only [he,← sum_div,sum_add_distrib,← mul_sum,h₁,h _ h₂,h _ h₃]
  norm_num

lemma Supported.block (h₀ : 0 ∈ S) (hn : ∀ x ∈ S, -x ∈ S)
    {f : G → ℝ} (h : Supported S m f) (ht : T ⊆ S) :
    Supported S (m + T.card) (fun w => (∏ x ∈ T, single x w) * f w) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert x T hx ih =>
    have hh := ht (mem_insert_self x T)
    have e := (ih ((subset_insert x T).trans ht)).step h₀ hh (hn x hh)
    simp only [prod_insert hx,card_insert_of_notMem hx,← Nat.add_assoc,mul_assoc]
    exact e

def kernel (T : Finset (Fourier.Char G)) (R : ℕ) (w : G) :=
  (∏ x ∈ T, single x w)^R

lemma support_kernel (h₀ : 0 ∈ S) (hn : ∀ x ∈ S, -x ∈ S) (ht : T ⊆ S) (R : ℕ) :
    Supported S (R*T.card) (kernel T R) := by
  induction R with
  | zero => unfold kernel; simpa only [zero_mul,pow_zero] using supported_one S
  | succ R ih =>
    rw [Nat.succ_mul]
    unfold kernel
    simpa only [kernel,pow_succ'] using ih.block h₀ hn ht

#print axioms support_kernel
end Cyclic.Orders.NearFour.WordProof
end
