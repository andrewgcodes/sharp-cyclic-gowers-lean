import OrdersApexExactFourWeylDefs

/-! Orient a coefficient by its conjugate divided by itself. Applying
Cauchy--Schwarz after tensoring gives a Gram matrix with ordinary,
rather than absolute, squares. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Weyl
open Finset Gowers
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]

lemma mean_sq (f : X → ℂ) :
    (𝔼 x, f x)^2 = 𝔼 z : X × X, f z.1 * f z.2 := by
  rw [sq,expect_prod,expect_mul]
  exact expect_congr rfl fun _ _ => by rw [mul_expect]

lemma abs_sq (f : X → ℂ) :
    (↑(‖𝔼 x, f x‖^2) : ℂ) = 𝔼 x, 𝔼 y, f x * conj (f y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,conj_expect,expect_mul]
  exact expect_congr rfl fun _ _ => by rw [mul_expect]

lemma exchange (f : X → T → T → ℂ) :
    (𝔼 x, 𝔼 i, 𝔼 j, f x i j) = 𝔼 i, 𝔼 j, 𝔼 x, f x i j := by
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => by rw [expect_comm]

lemma expand_gram (U : T → X → ℂ) (a : T → ℂ) :
    (↑(𝔼 x, ‖𝔼 i, a i * U i x‖^2) : ℂ) =
      𝔼 i, 𝔼 j, a i * conj (a j) * 𝔼 x, U i x * conj (U j x) := by
  simp only [Complex.ofReal_expect,abs_sq]
  rw [exchange]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [mul_expect]
  apply expect_congr rfl
  intro x _
  rw [map_mul]
  ring

lemma gram [Nonempty X] (U : T → X → ℂ) (a : T → ℂ)
    (F : X → ℂ) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖𝔼 i, a i * 𝔼 x, U i x * F x‖^2 ≤
      ‖𝔼 i, 𝔼 j, a i * conj (a j) * 𝔼 x, U i x * conj (U j x)‖ := by
  let B := fun x => 𝔼 i, a i * U i x
  have he : (𝔼 i, a i * 𝔼 x, U i x * F x) = 𝔼 x, B x * conj (conj (F x)) := by
    simp only [B,starRingEnd_self_apply,expect_mul,mul_expect,mul_assoc]
    rw [expect_comm]
  have h₁ : (𝔼 x, ‖conj (F x)‖^2) ≤ 1 := by
    refine expect_le univ_nonempty fun x _ => ?_
    rw [Complex.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he,← expand_gram,Complex.norm_real,Real.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)]
  exact (complex_CS B (fun x => conj (F x))).trans
    (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) h₁)

lemma gram_square [Nonempty X] (U : T → X → ℂ) (a : T → ℂ)
    (F : X → ℂ) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖𝔼 i, a i * (𝔼 x, U i x * F x)^2‖^2 ≤
      ‖𝔼 i, 𝔼 j, a i * conj (a j) * (𝔼 x, U i x * conj (U j x))^2‖ := by
  let V := fun i (z : X × X) => U i z.1 * U i z.2
  let B := fun z : X × X => F z.1 * F z.2
  have hb (z : X × X) : ‖B z‖ ≤ 1 := by
    rw [show B z = _ * _ from rfl,norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
  have hv (i) : (𝔼 x, U i x * F x)^2 = 𝔼 z, V i z * B z := by
    rw [mean_sq]
    apply expect_congr rfl
    intro z _
    unfold V B
    ring
  have hpair (i j) :
      (𝔼 x, U i x * conj (U j x))^2 = 𝔼 z, V i z * conj (V j z) := by
    rw [mean_sq]
    apply expect_congr rfl
    intro z _
    unfold V
    rw [map_mul]
    ring
  simp only [hv,hpair]
  exact gram V a B hb

def orient (z : ℂ) := conj z / z

lemma orient_norm (z : ℂ) : ‖orient z‖ ≤ 1 := by
  rw [orient,norm_div,Complex.norm_conj]
  rcases eq_or_ne z 0 with rfl|h
  · simp
  exact (div_self (norm_ne_zero_iff.mpr h)).le

lemma orient_mul (z : ℂ) : orient z * z^2 = (↑(‖z‖^2):ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [orient,sq,← mul_assoc,div_mul_cancel₀ _ h,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

#print axioms gram_square
#print axioms orient_mul
end Cyclic.Orders.NearFour.Exact.Weyl
end
